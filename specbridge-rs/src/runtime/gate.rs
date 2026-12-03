//! Async machine-local BSD flock admission using Python's exact slot namespace.
//! Share clones per caller to preserve lower local limits. All participants must
//! agree on machine width and directory. Slot files are persistent, never unlinked.
//! Admission has no API timeout; its wait is exposed separately. Not reentrant:
//! pass a borrowed lease through nested wrappers. Retain Lean leases until child
//! shutdown/reaping. CLOEXEC prevents accidental exec inheritance. Continuing a
//! forked Rust runtime is unsupported (Python installs its own at-fork cleanup).

use std::{
    fs::{self, File},
    io,
    os::{
        fd::{AsFd, BorrowedFd},
        unix::fs::{DirBuilderExt, MetadataExt},
    },
    path::{Path, PathBuf},
    sync::{Arc, Mutex, MutexGuard},
    time::{Duration, Instant},
};
use tokio::sync::{OwnedSemaphorePermit, Semaphore};

pub const LLM_DEFAULT_CONCURRENCY: usize = 32;
pub const LLM_MAX_CONCURRENCY: usize = 32;
pub const LEAN_DEFAULT_CONCURRENCY: usize = 16;
pub const LLM_LOCK_DIR: &str = "/tmp/nlspec-llm-slots";
pub const LEAN_LOCK_DIR: &str = "/tmp/nlspec-lean-slots";
const POLL_INTERVAL: Duration = Duration::from_millis(10);
fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}
fn env_limit(name: &str, default: usize) -> io::Result<usize> {
    match std::env::var(name) {
        Ok(value) => value
            .trim()
            .parse::<usize>()
            .ok()
            .filter(|n| *n > 0)
            .ok_or_else(|| invalid(&format!("{name} must be a positive integer"))),
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(error) => Err(invalid(&error.to_string())),
    }
}
/// Same effective ceiling as utils.llm_capacity; caller budgets only lower it.
pub fn effective_llm_limit(requested: Option<usize>) -> io::Result<usize> {
    llm_limits(
        env_limit("NLSPEC_LLM_MAX_CONCURRENCY", LLM_DEFAULT_CONCURRENCY)?,
        requested,
    )
    .map(|(_, local)| local)
}
fn llm_limits(ceiling: usize, requested: Option<usize>) -> io::Result<(usize, usize)> {
    if ceiling == 0 || requested == Some(0) {
        return Err(invalid("LLM concurrency must be positive"));
    }
    let machine = ceiling.min(LLM_MAX_CONCURRENCY);
    Ok((machine, requested.unwrap_or(machine).min(machine)))
}
fn lean_machine_width(requested: usize) -> usize {
    requested.min(LEAN_DEFAULT_CONCURRENCY)
}

#[derive(Debug, Default, Clone, Copy)]
pub struct GateSnapshot {
    pub waiting: u64,
    pub active: u64,
    pub admitted: u64,
    pub cancelled: u64,
    pub failed: u64,
    pub admission_wait: Duration,
    pub cancelled_wait: Duration,
    pub failed_wait: Duration,
}
struct Inner {
    root: PathBuf,
    machine_width: usize,
    local_width: usize,
    local: Arc<Semaphore>,
    state: Mutex<GateSnapshot>,
}
impl Inner {
    fn state(&self) -> MutexGuard<'_, GateSnapshot> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }
}
/// Clones share local capacity; flock shares machine capacity with Python.
#[derive(Clone)]
pub struct MachineGate(Arc<Inner>);
impl MachineGate {
    pub async fn llm(requested: Option<usize>) -> io::Result<Self> {
        let (machine, local) = llm_limits(
            env_limit("NLSPEC_LLM_MAX_CONCURRENCY", LLM_DEFAULT_CONCURRENCY)?,
            requested,
        )?;
        Self::open(
            std::env::var_os("NLSPEC_LLM_LOCK_DIR")
                .map(PathBuf::from)
                .unwrap_or_else(|| LLM_LOCK_DIR.into()),
            machine,
            local,
        )
        .await
    }
    /// Independent Lean namespace, global default and hard ceiling 16.
    /// Python accepts larger positive env values; Rust deliberately caps those.
    /// `requested` is local only and never changes machine slot width.
    pub async fn lean(requested: Option<usize>) -> io::Result<Self> {
        let machine = lean_machine_width(env_limit(
            "NLSPEC_LEAN_GLOBAL_MAX_PROCESSES",
            LEAN_DEFAULT_CONCURRENCY,
        )?);
        Self::open(
            std::env::var_os("NLSPEC_LEAN_LOCK_DIR")
                .map(PathBuf::from)
                .unwrap_or_else(|| LEAN_LOCK_DIR.into()),
            machine,
            requested.unwrap_or(machine).min(machine),
        )
        .await
    }
    // Private so production callers cannot accidentally split the Python namespace.
    async fn open(root: PathBuf, machine: usize, local: usize) -> io::Result<Self> {
        if machine == 0 || local == 0 || local > machine || local > Semaphore::MAX_PERMITS {
            return Err(invalid("invalid gate widths"));
        }
        let root = tokio::task::spawn_blocking(move || {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(&root)?;
            let root = fs::canonicalize(root)?;
            if fs::metadata(&root)?.uid() != rustix::process::geteuid().as_raw() {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "semaphore namespace must belong to current user",
                ));
            }
            Ok(root)
        })
        .await
        .map_err(io::Error::other)??;
        Ok(Self(Arc::new(Inner {
            root,
            machine_width: machine,
            local_width: local,
            local: Arc::new(Semaphore::new(local)),
            state: Mutex::new(GateSnapshot::default()),
        })))
    }
    pub fn directory(&self) -> &Path {
        &self.0.root
    }
    pub fn machine_width(&self) -> usize {
        self.0.machine_width
    }
    pub fn local_width(&self) -> usize {
        self.0.local_width
    }
    pub fn snapshot(&self) -> GateSnapshot {
        *self.0.state()
    }
    /// No blocking filesystem operations run on the executor. Cancellation drops
    /// the local permit. An in-progress blocking scan finishes once; an unobserved
    /// result owns and closes any acquired fd, never continuing to poll detached.
    pub async fn acquire(&self) -> io::Result<GateLease> {
        let mut wait = Wait::new(self.0.clone());
        match self.acquire_inner().await {
            Ok((file, permit)) => {
                let elapsed = wait.finish(true);
                Ok(GateLease {
                    file,
                    _permit: permit,
                    inner: self.0.clone(),
                    admission_wait: elapsed,
                })
            }
            Err(error) => {
                wait.finish(false);
                Err(error)
            }
        }
    }
    async fn acquire_inner(&self) -> io::Result<(File, OwnedSemaphorePermit)> {
        let permit = self
            .0
            .local
            .clone()
            .acquire_owned()
            .await
            .map_err(io::Error::other)?;
        loop {
            let inner = self.0.clone();
            let file =
                tokio::task::spawn_blocking(move || try_slot(&inner.root, inner.machine_width))
                    .await
                    .map_err(io::Error::other)??;
            if let Some(file) = file {
                return Ok((file, permit));
            }
            tokio::time::sleep(POLL_INTERVAL).await;
        }
    }
}
struct Wait {
    inner: Arc<Inner>,
    started: Instant,
    finished: bool,
}
impl Wait {
    fn new(inner: Arc<Inner>) -> Self {
        inner.state().waiting += 1;
        Self {
            inner,
            started: Instant::now(),
            finished: false,
        }
    }
    fn finish(&mut self, admitted: bool) -> Duration {
        let elapsed = self.started.elapsed();
        let mut state = self.inner.state();
        state.waiting -= 1;
        if admitted {
            state.admitted += 1;
            state.active += 1;
            state.admission_wait += elapsed;
        } else {
            state.failed += 1;
            state.failed_wait += elapsed;
        }
        self.finished = true;
        elapsed
    }
}
impl Drop for Wait {
    fn drop(&mut self) {
        if !self.finished {
            let mut state = self.inner.state();
            state.waiting -= 1;
            state.cancelled += 1;
            state.cancelled_wait += self.started.elapsed();
        }
    }
}
/// Keep through the admitted operation. Closing releases flock; never LOCK_UN,
/// since an intentionally duplicated child fd must retain its lease.
#[must_use]
pub struct GateLease {
    file: File,
    _permit: OwnedSemaphorePermit,
    inner: Arc<Inner>,
    admission_wait: Duration,
}
impl GateLease {
    pub fn admission_wait(&self) -> Duration {
        self.admission_wait
    }
}
impl AsFd for GateLease {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.file.as_fd()
    }
}
impl Drop for GateLease {
    fn drop(&mut self) {
        self.inner.state().active -= 1;
    }
}
fn try_slot(root: &Path, width: usize) -> io::Result<Option<File>> {
    for index in 0..width {
        let file = File::from(rustix::fs::open(
            root.join(format!("slot-{index}.lock")),
            rustix::fs::OFlags::CREATE
                | rustix::fs::OFlags::RDWR
                | rustix::fs::OFlags::CLOEXEC
                | rustix::fs::OFlags::NOFOLLOW,
            rustix::fs::Mode::from_bits_truncate(0o600),
        )?);
        if file.metadata()?.uid() != rustix::process::geteuid().as_raw() {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "semaphore slot must belong to current user",
            ));
        }
        if !file.metadata()?.is_file() {
            return Err(invalid("slot must be regular file"));
        }
        if try_lock(&file)? {
            return Ok(Some(file));
        }
    }
    Ok(None)
}
// Safe BSD flock wrapper preserves Python fcntl.flock interoperability on MSRV1.85.
fn try_lock(file: &File) -> io::Result<bool> {
    match rustix::fs::flock(file, rustix::fs::FlockOperation::NonBlockingLockExclusive) {
        Ok(()) => Ok(true),
        Err(error) => {
            let error = io::Error::from(error);
            if error.kind() == io::ErrorKind::WouldBlock {
                Ok(false)
            } else {
                Err(error)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        os::fd::AsRawFd,
        process::Stdio,
        sync::atomic::{AtomicU64, AtomicUsize, Ordering},
    };
    use tokio::{
        io::{AsyncBufReadExt, AsyncWriteExt, BufReader},
        process::Command as TokioCommand,
        time::timeout,
    };

    static NEXT: AtomicU64 = AtomicU64::new(0);
    struct TempRoot(PathBuf);
    impl TempRoot {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "nlspec-gate-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for TempRoot {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
    async fn gate(root: &TempRoot, machine: usize, local: usize) -> MachineGate {
        MachineGate::open(root.0.clone(), machine, local)
            .await
            .unwrap()
    }

    #[test]
    fn limits_keep_machine_width_distinct_from_caller_width() {
        assert_eq!(lean_machine_width(16), 16);
        assert_eq!(lean_machine_width(128), 16);
        assert_eq!(lean_machine_width(3), 3);
        assert_eq!(LLM_DEFAULT_CONCURRENCY, 32);
        assert_eq!(LLM_MAX_CONCURRENCY, 32);
        assert_eq!(LLM_LOCK_DIR, "/tmp/nlspec-llm-slots");
        assert_eq!(llm_limits(LLM_DEFAULT_CONCURRENCY, None).unwrap(), (32, 32));
        assert_eq!(llm_limits(15, None).unwrap(), (15, 15));
        assert_eq!(llm_limits(8, Some(32)).unwrap(), (8, 8));
        assert_eq!(llm_limits(128, None).unwrap(), (32, 32));
        assert_eq!(llm_limits(128, Some(4)).unwrap(), (32, 4));
        assert_eq!(llm_limits(32, Some(8)).unwrap(), (32, 8));
        assert_eq!(llm_limits(300, Some(200)).unwrap(), (32, 32));
        assert_eq!(
            llm_limits(0, None).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        assert_eq!(
            llm_limits(15, Some(0)).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
    }

    #[tokio::test]
    async fn local_cap_is_enforced_and_cancelled_waiter_does_not_leak_a_permit() {
        let root = TempRoot::new();
        let gate = gate(&root, LLM_MAX_CONCURRENCY, 1).await;
        let lease = gate.acquire().await.unwrap();
        assert_eq!(gate.snapshot().active, 1);
        assert!(
            timeout(Duration::from_millis(40), gate.acquire())
                .await
                .is_err()
        );
        let snapshot = gate.snapshot();
        assert_eq!(snapshot.waiting, 0);
        assert_eq!(snapshot.cancelled, 1);
        assert_eq!(snapshot.active, 1);
        drop(lease);
        assert_eq!(gate.snapshot().active, 0);
        let next = timeout(Duration::from_secs(1), gate.acquire())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(gate.snapshot().active, 1);
        drop(next);
        assert_eq!(gate.snapshot().active, 0);
        assert_eq!(gate.snapshot().admitted, 2);
    }

    #[tokio::test]
    async fn independently_lower_callers_scan_the_same_machine_width() {
        let root = TempRoot::new();
        let first_gate = gate(&root, 3, 1).await;
        let second_gate = gate(&root, 3, 1).await;
        let first = first_gate.acquire().await.unwrap();
        let second = timeout(Duration::from_secs(1), second_gate.acquire())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(first_gate.machine_width(), 3);
        assert_eq!(first_gate.local_width(), 1);
        assert_eq!(first.as_fd().as_raw_fd(), first.file.as_raw_fd());
        assert_eq!(second_gate.snapshot().active, 1);
        assert!(root.0.join("slot-0.lock").exists());
        assert!(root.0.join("slot-1.lock").exists());
        drop((first, second));
    }

    #[tokio::test]
    async fn independent_lower_callers_fill_thirty_two_kernel_slots() {
        let root = TempRoot::new();
        let mut callers = Vec::new();
        let mut leases = Vec::new();
        for _ in 0..4 {
            let (machine, local) = llm_limits(128, Some(8)).unwrap();
            let caller = gate(&root, machine, local).await;
            for _ in 0..8 {
                leases.push(
                    timeout(Duration::from_secs(2), caller.acquire())
                        .await
                        .unwrap()
                        .unwrap(),
                );
            }
            assert_eq!(caller.snapshot().active, 8);
            callers.push(caller);
        }
        let contender = gate(&root, LLM_MAX_CONCURRENCY, LLM_MAX_CONCURRENCY).await;
        assert!(
            timeout(Duration::from_millis(60), contender.acquire())
                .await
                .is_err()
        );
        assert_eq!(fs::read_dir(&root.0).unwrap().count(), 32);
        assert!(root.0.join("slot-31.lock").exists());
        assert!(!root.0.join("slot-32.lock").exists());

        // A released kernel slot remains unavailable to a caller at its local cap.
        drop(leases.pop());
        assert!(
            timeout(Duration::from_millis(40), callers[0].acquire())
                .await
                .is_err()
        );
        let replacement = timeout(Duration::from_secs(2), contender.acquire())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(contender.snapshot().active, 1);
        drop((replacement, leases));
        assert_eq!(fs::read_dir(&root.0).unwrap().count(), 32);
        assert!(callers.iter().all(|caller| caller.snapshot().active == 0));
    }

    #[tokio::test]
    async fn cancelled_machine_queue_wait_releases_local_permit_and_later_admits() {
        let root = TempRoot::new();
        let owner = gate(&root, 1, 1).await;
        let waiter = gate(&root, 1, 1).await;
        let lease = owner.acquire().await.unwrap();
        assert!(
            timeout(Duration::from_millis(40), waiter.acquire())
                .await
                .is_err()
        );
        assert_eq!(waiter.snapshot().cancelled, 1);
        assert_eq!(waiter.snapshot().waiting, 0);
        drop(lease);
        let next = timeout(Duration::from_secs(1), waiter.acquire())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(waiter.snapshot().admitted, 1);
        drop(next);
    }

    #[tokio::test]
    async fn python_process_flock_blocks_rust_and_event_loop_keeps_running() {
        let root = TempRoot::new();
        let gate = gate(&root, 1, 1).await;
        let path = root.0.join("slot-0.lock");
        let script = r#"
import fcntl, os, sys
fd = os.open(sys.argv[1], os.O_CREAT | os.O_RDWR | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
fcntl.flock(fd, fcntl.LOCK_EX)
print('locked', flush=True)
sys.stdin.readline()
"#;
        let mut child = TokioCommand::new("python3")
            .arg("-c")
            .arg(script)
            .arg(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .kill_on_drop(true)
            .spawn()
            .expect("python3 is required for flock interop test");
        let stdout = child.stdout.take().unwrap();
        let mut output = BufReader::new(stdout);
        let mut line = String::new();
        timeout(Duration::from_secs(5), output.read_line(&mut line))
            .await
            .unwrap()
            .unwrap();
        assert_eq!(line.trim(), "locked");

        let ticker = Arc::new(AtomicUsize::new(0));
        let tick_count = ticker.clone();
        let tick_task = tokio::spawn(async move {
            let mut interval = tokio::time::interval(Duration::from_millis(2));
            loop {
                interval.tick().await;
                tick_count.fetch_add(1, Ordering::Relaxed);
            }
        });
        let waiting_gate = gate.clone();
        let acquisition = tokio::spawn(async move { waiting_gate.acquire().await });
        tokio::time::sleep(Duration::from_millis(60)).await;
        assert!(
            ticker.load(Ordering::Relaxed) >= 5,
            "flock probing blocked Tokio runtime"
        );
        assert!(
            !acquisition.is_finished(),
            "Rust bypassed Python's exclusive lock"
        );

        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"release\n")
            .await
            .unwrap();
        timeout(Duration::from_secs(5), child.wait())
            .await
            .unwrap()
            .unwrap();
        let lease = timeout(Duration::from_secs(2), acquisition)
            .await
            .unwrap()
            .unwrap()
            .unwrap();
        assert_eq!(gate.snapshot().admitted, 1);
        drop(lease);
        tick_task.abort();
        let _ = tick_task.await;
    }

    #[tokio::test]
    async fn rust_lease_blocks_python_and_python_can_acquire_after_release() {
        let root = TempRoot::new();
        let gate = gate(&root, 1, 1).await;
        let lease = gate.acquire().await.unwrap();
        let path = root.0.join("slot-0.lock");
        let script = r#"
import fcntl, os, sys
fd = os.open(sys.argv[1], os.O_CREAT | os.O_RDWR | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
try:
    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
except BlockingIOError:
    sys.exit(23)
"#;
        let probe = || {
            let mut command = TokioCommand::new("python3");
            command.arg("-c").arg(script).arg(&path);
            command
        };
        assert_eq!(probe().status().await.unwrap().code(), Some(23));
        drop(lease);
        assert!(probe().status().await.unwrap().success());
        assert!(path.exists());
    }

    #[tokio::test]
    async fn failures_release_permits_and_are_accounted_separately() {
        let root = TempRoot::new();
        let gate = gate(&root, 1, 1).await;
        fs::remove_dir(&root.0).unwrap();
        fs::write(&root.0, "block the gate directory").unwrap();
        assert!(gate.acquire().await.is_err());
        let snapshot = gate.snapshot();
        assert_eq!(snapshot.failed, 1);
        assert_eq!(snapshot.cancelled, 0);
        assert_eq!(snapshot.active, 0);
        assert_eq!(snapshot.waiting, 0);
        fs::remove_file(&root.0).unwrap();
        fs::create_dir(&root.0).unwrap();
        drop(gate.acquire().await.unwrap());
        assert_eq!(gate.snapshot().admitted, 1);
    }

    #[tokio::test]
    async fn aborting_an_admitted_task_releases_lease() {
        let root = TempRoot::new();
        let gate = gate(&root, 1, 1).await;
        let cloned = gate.clone();
        let (ready, started) = tokio::sync::oneshot::channel();
        let task = tokio::spawn(async move {
            let _lease = cloned.acquire().await.unwrap();
            ready.send(()).unwrap();
            std::future::pending::<()>().await;
        });
        started.await.unwrap();
        task.abort();
        assert!(task.await.unwrap_err().is_cancelled());
        drop(
            timeout(Duration::from_secs(1), gate.acquire())
                .await
                .unwrap()
                .unwrap(),
        );
        assert_eq!(gate.snapshot().active, 0);
    }

    #[tokio::test]
    async fn independent_lean_namespace_does_not_wait_for_llm() {
        let llm_root = TempRoot::new();
        let lean_root = TempRoot::new();
        let llm = gate(&llm_root, LLM_DEFAULT_CONCURRENCY, 1).await;
        let lean = gate(&lean_root, LEAN_DEFAULT_CONCURRENCY, 1).await;
        let llm_lease = llm.acquire().await.unwrap();
        let lean_lease = timeout(Duration::from_secs(1), lean.acquire())
            .await
            .unwrap()
            .unwrap();
        assert_eq!(lean.machine_width(), 16);
        assert_eq!(llm.machine_width(), 8);
        drop((llm_lease, lean_lease));
    }

    #[test]
    fn configured_environment_preserves_namespaces_and_clamps_lean() {
        const CHILD: &str = "NLSPEC_GATE_OFFLINE_TEST_CHILD";
        if std::env::var_os(CHILD).is_some() {
            let runtime = tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()
                .unwrap();
            runtime.block_on(async {
                let llm = MachineGate::llm(Some(2)).await.unwrap();
                let lean = MachineGate::lean(Some(3)).await.unwrap();
                assert_eq!((llm.machine_width(), llm.local_width()), (8, 2));
                assert_eq!((lean.machine_width(), lean.local_width()), (16, 3));
                assert_eq!(effective_llm_limit(Some(2)).unwrap(), 2);
                assert_eq!(
                    llm.directory(),
                    fs::canonicalize(std::env::var_os("NLSPEC_LLM_LOCK_DIR").unwrap()).unwrap()
                );
                assert_eq!(
                    lean.directory(),
                    fs::canonicalize(std::env::var_os("NLSPEC_LEAN_LOCK_DIR").unwrap()).unwrap()
                );
                let leases = (llm.acquire().await.unwrap(), lean.acquire().await.unwrap());
                drop(leases);
            });
            return;
        }
        let llm_root = TempRoot::new();
        let lean_root = TempRoot::new();
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("configured_environment_preserves_namespaces_and_clamps_lean")
            .env(CHILD, "1")
            .env("NLSPEC_LLM_MAX_CONCURRENCY", "128")
            .env("NLSPEC_LEAN_GLOBAL_MAX_PROCESSES", "128")
            .env("NLSPEC_LLM_LOCK_DIR", &llm_root.0)
            .env("NLSPEC_LEAN_LOCK_DIR", &lean_root.0)
            .status()
            .unwrap();
        assert!(status.success());
    }

    #[test]
    fn cancellation_during_blocking_pool_queue_drops_unobserved_fd() {
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .max_blocking_threads(1)
            .build()
            .unwrap();
        runtime.block_on(async {
            let root = TempRoot::new();
            let gate = gate(&root, 1, 1).await;
            let (ready, started) = tokio::sync::oneshot::channel();
            let (release, blocked) = std::sync::mpsc::channel();
            let blocker = tokio::task::spawn_blocking(move || {
                ready.send(()).unwrap();
                blocked.recv().unwrap();
            });
            started.await.unwrap();
            let mut acquisition = Box::pin(gate.acquire());
            // Queue the scan behind a deliberately occupied blocking worker.
            std::future::poll_fn(|cx| {
                assert!(std::future::Future::poll(acquisition.as_mut(), cx).is_pending());
                std::task::Poll::Ready(())
            })
            .await;
            drop(acquisition);
            assert_eq!(gate.snapshot().cancelled, 1);
            assert_eq!(gate.snapshot().waiting, 0);
            release.send(()).unwrap();
            blocker.await.unwrap();
            // Single worker ensures the detached scan and result cleanup finish.
            tokio::task::spawn_blocking(|| ()).await.unwrap();
            let lease = timeout(Duration::from_secs(1), gate.acquire())
                .await
                .unwrap()
                .unwrap();
            drop(lease);
            assert_eq!(gate.snapshot().active, 0);
        });
    }

    #[tokio::test]
    async fn descriptors_are_cloexec_and_slot_files_are_persistent() {
        let root = TempRoot::new();
        let gate = gate(&root, 1, 1).await;
        let lease = gate.acquire().await.unwrap();
        let flags = rustix::io::fcntl_getfd(&lease).unwrap();
        assert!(flags.contains(rustix::io::FdFlags::CLOEXEC));
        let slot = root.0.join("slot-0.lock");
        drop(lease);
        assert!(slot.exists());
    }
}
