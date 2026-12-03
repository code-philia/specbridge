//! Persistent, serial Lean JSON-lines workers used by the production checker.
//!
//! Integration: build one `LeanReplHelper`, then start a small fixed number of
//! `LeanRepl`s with the SAME cloned MachineGate used for ordinary Lean checks.
//! Each worker holds one lease even while idle. `check` takes a command body;
//! the adapter prepends the worker's exact import header. Checkpoints are always
//! disabled. A failed transport poisons the worker; callers must explicitly start
//! another. Lean `ok: false` is a normal response, not a transport failure.
//!
//! process.rs currently exposes only null stdin. Compilation uses its admitted
//! runner; the interactive supervisor below mirrors its ownership contract:
//! dropping a request/owner signals cancellation, never aborts the supervisor,
//! and the supervisor retains admission until group kill and child wait finish.
//! Keep Tokio alive through `close().await` for acknowledged cleanup. As with
//! process.rs, abrupt runtime/process shutdown cannot guarantee async reaping.

use crate::runtime::lean_server::{LeanRequest, LeanResponse, Manager, ServerKey};
use crate::runtime::{
    gate::{GateLease, MachineGate},
    process::{ProcessLimits, ProcessOutcome, ProcessSpec, spawn_admitted},
};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    process::Stdio,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use tokio::{
    io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader},
    process::{Child, ChildStdin, ChildStdout, Command},
    sync::{Semaphore, mpsc, oneshot},
    task::JoinHandle,
    time::{Instant, timeout},
};

// Build the exact reviewed source bundled with this Rust artifact. Never patch
// the Lean helper or trust a glob-selected, possibly stale cached executable.
const HELPER_SOURCE: &[u8] = include_bytes!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../agentic-prover/agentic_prover/lean_repl.lean"
));
static BUILD_ID: AtomicU64 = AtomicU64::new(0);

#[derive(Clone)]
pub struct LeanServerClient {
    manager: Manager,
    key: ServerKey,
}

impl LeanServerClient {
    /// Opt-in transport for a server built with the same reviewed header/key.
    /// The server response remains subject to the caller's exact audit target.
    pub fn new(manager: Manager, key: ServerKey) -> Self {
        Self { manager, key }
    }

    pub async fn check(
        &self,
        body: &str,
        file_name: &str,
        audit_target: &str,
    ) -> Result<LeanReplResponse> {
        let response: LeanResponse = crate::runtime::lean_server::request(
            &self.manager.config(),
            &self.key,
            &LeanRequest {
                id: file_name.to_owned(),
                theorem: file_name.to_owned(),
                source: body.to_owned(),
                audit_target: audit_target.to_owned(),
                polarity: String::new(),
            },
        )
        .await?;
        ensure!(response.id == file_name, "server response id mismatch");
        if !response.ok {
            bail!(
                response
                    .error
                    .unwrap_or_else(|| "Lean server rejected request".into())
            );
        }
        Ok(LeanReplResponse {
            id: 0,
            ok: true,
            output: response.output,
            trust_report: response.trust_report,
            checkpoint_key: String::new(),
            queue_seconds: 0.0,
            process_seconds: 0.0,
            worker_startup_seconds: 0.0,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub struct LeanReplLimits {
    pub startup_timeout: Duration,
    pub request_timeout: Duration,
    pub idle_timeout: Duration,
    /// Bounds both request serialization and one response line (including LF).
    pub message_bytes: usize,
    /// Retain at most this many stderr bytes; continue draining the rest.
    pub stderr_bytes: usize,
}
impl Default for LeanReplLimits {
    fn default() -> Self {
        Self {
            startup_timeout: Duration::from_secs(60),
            request_timeout: Duration::from_secs(45),
            idle_timeout: Duration::from_secs(30),
            message_bytes: 4 * 1024 * 1024,
            stderr_bytes: 64 * 1024,
        }
    }
}
impl LeanReplLimits {
    fn validate(self) -> Result<Self> {
        for duration in [
            self.startup_timeout,
            self.request_timeout,
            self.idle_timeout,
        ] {
            ensure!(
                !duration.is_zero() && Instant::now().checked_add(duration).is_some(),
                "REPL timeouts must be positive and fit the monotonic clock"
            );
        }
        ensure!(
            (1..=16 * 1024 * 1024).contains(&self.message_bytes),
            "invalid REPL message cap"
        );
        ensure!(
            (1..=16 * 1024 * 1024).contains(&self.stderr_bytes),
            "invalid REPL stderr cap"
        );
        Ok(self)
    }
}

struct BuildDirectory(PathBuf, bool);
impl Drop for BuildDirectory {
    fn drop(&mut self) {
        if self.1 {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

/// A fresh helper built from HELPER_SOURCE with the repository's exact pinned
/// lean-toolchain. Share clones across workers. Immutable build files remain in
/// the caller-owned scratch directory (also after cancellation); remove scratch
/// only after builds/workers settle. Build failures never use old binaries.
#[derive(Clone)]
pub struct LeanReplHelper {
    directory: Arc<BuildDirectory>,
    repository: PathBuf,
    toolchain: String,
    executable: PathBuf,
}
impl LeanReplHelper {
    pub async fn build(repository: &Path, scratch: &Path, gate: &MachineGate) -> Result<Self> {
        let repository = tokio::fs::canonicalize(repository).await?;
        let toolchain = tokio::fs::read_to_string(repository.join("lean-toolchain")).await?;
        let toolchain = toolchain.trim().to_owned();
        ensure!(
            !toolchain.is_empty()
                && !toolchain.chars().any(char::is_whitespace)
                && !toolchain.starts_with('-'),
            "expected an explicit lean-toolchain pin"
        );
        tokio::fs::create_dir_all(scratch).await?;
        let scratch = tokio::fs::canonicalize(scratch).await?;
        let mut directory = new_directory(&scratch).await?;
        // Retain immutable build inputs in scratch. process.rs owns compiler
        // reaping after cancellation but cannot own arbitrary cleanup guards;
        // removing inputs here could race that admitted compiler. The caller
        // may remove scratch after all helper builds/workers have settled.
        directory.1 = false;
        let directory = Arc::new(directory);
        let source = directory.0.join("NativeLiveLeanRepl.lean");
        let c_file = directory.0.join("helper.c");
        let executable = directory.0.join("helper");
        tokio::fs::write(&source, HELPER_SOURCE).await?;
        for args in [
            vec![
                OsString::from("lean"),
                "-R".into(),
                directory.0.clone().into(),
                "-c".into(),
                c_file.clone().into(),
                source.into(),
            ],
            vec![
                "leanc".into(),
                "-O3".into(),
                "-rdynamic".into(),
                "-o".into(),
                executable.clone().into(),
                c_file.into(),
            ],
        ] {
            let spec = ProcessSpec::new(
                "elan",
                ProcessLimits::new(Duration::from_secs(180), Duration::from_secs(2), 256 * 1024)
                    .map_err(anyhow::Error::msg)?,
            )
            .map_err(anyhow::Error::msg)?
            .arg("run")
            .arg(&toolchain)
            .arg("lake")
            .arg("-d")
            .arg(&repository)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .arg("env");
            let spec = args
                .into_iter()
                .fold(spec, |spec, arg| spec.arg(arg))
                .own_process_group();
            let lease = gate.acquire().await?;
            match spawn_admitted(spec, lease).wait().await {
                ProcessOutcome::Exited { status, .. } if status.success() => {}
                outcome => bail!("fresh Lean REPL helper build failed: {outcome:?}"),
            }
        }
        Ok(Self {
            directory,
            repository,
            toolchain,
            executable,
        })
    }

    #[allow(dead_code)]
    pub fn executable(&self) -> &Path {
        &self.executable
    }
    #[allow(dead_code)]
    pub fn toolchain(&self) -> &str {
        &self.toolchain
    }
}

async fn new_directory(root: &Path) -> Result<BuildDirectory> {
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let path = root.join(format!(
        "native-lean-repl-{}-{stamp}-{}",
        std::process::id(),
        BUILD_ID.fetch_add(1, Ordering::Relaxed)
    ));
    // create_dir fails on a collision, never reuses another worker's directory.
    tokio::fs::create_dir(&path).await?;
    Ok(BuildDirectory(path, true))
}

const POOL_SIZE: usize = 6;
pub const POOL_HEADER: &str =
    "import CleverImports\nimport CleverDataset.ImprovedMickey.Problem10\n";

type WorkerStarter = dyn Fn() -> std::pin::Pin<Box<dyn std::future::Future<Output = Result<LeanRepl>> + Send>>
    + Send
    + Sync;

/// Fixed-capacity pool. Failed requests remain errors; an empty slot starts a
/// fresh REPL on a later request, using the same helper, limits and gate.
pub struct LeanReplPool {
    slots: Arc<Semaphore>,
    workers: Arc<Mutex<Vec<LeanRepl>>>,
    admission_wait_seconds: f64,
    start_worker: Arc<WorkerStarter>,
    next_request_id: AtomicU64,
    worker_count: u32,
    key: Option<ServerKey>,
}
impl LeanReplPool {
    pub async fn start(
        repository: &Path,
        scratch: &Path,
        lean_path: OsString,
        gate: &MachineGate,
        limits: LeanReplLimits,
    ) -> Result<Self> {
        let worker_count = POOL_SIZE.min(gate.local_width().saturating_sub(1).max(1));
        let support_root = std::env::split_paths(&lean_path)
            .next()
            .context("missing run-local Lean support path")?;
        let helper = LeanReplHelper::build(repository, scratch, gate).await?;
        let key = ServerKey::from_built_support(
            repository,
            helper.toolchain(),
            &lean_path,
            &exact_header(POOL_HEADER)?,
            HELPER_SOURCE,
            helper.executable(),
            &[
                support_root.join("CleverImports.olean"),
                support_root.join("CleverDataset/ImprovedMickey/Problem10.olean"),
            ],
        )?;
        let gate = gate.clone();
        let start_worker: Arc<WorkerStarter> = Arc::new(move || {
            let helper = helper.clone();
            let lean_path = lean_path.clone();
            let gate = gate.clone();
            Box::pin(
                async move { LeanRepl::start(helper, POOL_HEADER, lean_path, &gate, limits).await },
            )
        });
        let mut workers: Vec<LeanRepl> = Vec::with_capacity(worker_count);
        let mut admission_wait_seconds = 0.0;
        for _ in 0..worker_count {
            let worker = match start_worker().await {
                Ok(worker) => worker,
                Err(error) => {
                    let mut cleanup_errors = Vec::new();
                    for worker in workers {
                        if let Err(cleanup) = worker.close().await {
                            cleanup_errors.push(format!("{cleanup:#}"));
                        }
                    }
                    return Err(error.context(format!(
                        "starting persistent Lean worker pool; cleanup errors: {}",
                        cleanup_errors.join("; ")
                    )));
                }
            };
            admission_wait_seconds += worker.admission_wait().as_secs_f64();
            workers.push(worker);
        }
        Ok(Self {
            slots: Arc::new(Semaphore::new(worker_count)),
            workers: Arc::new(Mutex::new(workers)),
            admission_wait_seconds,
            start_worker,
            next_request_id: AtomicU64::new(1),
            worker_count: worker_count as u32,
            key: Some(key),
        })
    }

    /// `body` is passed byte-for-byte after the fixed import header. It should
    /// contain support declarations, candidate source, and any desired suffix.
    pub async fn check(
        &self,
        body: &str,
        file_name: &str,
        audit_target: &str,
    ) -> Result<LeanReplResponse> {
        let queued = Instant::now();
        let permit = self.slots.clone().acquire_owned().await?;
        let queue_seconds = queued.elapsed().as_secs_f64();
        let worker = self.workers.lock().expect("REPL pool mutex poisoned").pop();
        let start_worker = self.start_worker.clone();
        let workers = self.workers.clone();
        let body = body.to_owned();
        let file_name = file_name.to_owned();
        let audit_target = audit_target.to_owned();
        let request_id = self
            .next_request_id
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .map_err(|_| anyhow::anyhow!("REPL request id exhausted"))?;
        let (done, result) = oneshot::channel();
        tokio::spawn(async move {
            let mut done = done;
            let checked = async {
            let startup = Instant::now();
            let (mut worker, worker_startup_seconds) = match worker {
                Some(worker) => (worker, 0.0),
                None => {
                    let worker = tokio::select! {
                        biased;
                        _ = done.closed() => bail!("Lean REPL replacement caller cancelled"),
                        worker = start_worker() => worker.context("starting replacement Lean REPL worker")?,
                    };
                    (worker, startup.elapsed().as_secs_f64())
                }
            };
            let started = Instant::now();
            let checked = tokio::select! {
                biased;
                _ = done.closed() => Err(anyhow::anyhow!("Lean REPL pool caller cancelled")),
                checked = worker.check_with_id(&body, &file_name, &audit_target, request_id) => checked,
            };
                match checked {
                    Ok(mut response) => {
                        response.queue_seconds = queue_seconds;
                        response.worker_startup_seconds = worker_startup_seconds;
                        response.process_seconds = started.elapsed().as_secs_f64();
                        workers
                            .lock()
                            .expect("REPL pool mutex poisoned")
                            .push(worker);
                        Ok(response)
                    }
                    Err(error) => match worker.close().await {
                        Ok(()) => Err(error),
                        Err(cleanup) => Err(error.context(format!("REPL cleanup failed: {cleanup:#}"))),
                    },
                }
            }.await;
            let _ = done.send(checked);
            drop(permit);
        });
        result
            .await
            .context("Lean REPL request supervisor stopped")?
    }

    pub fn admission_wait_seconds(&self) -> f64 {
        self.admission_wait_seconds
    }

    pub fn server_key(&self) -> Option<&ServerKey> {
        self.key.as_ref()
    }

    pub async fn close(&self) -> Result<()> {
        let _all_slots = self
            .slots
            .clone()
            .acquire_many_owned(self.worker_count)
            .await?;
        self.slots.close();
        let workers = std::mem::take(&mut *self.workers.lock().expect("REPL pool mutex poisoned"));
        // Retain ownership through every cleanup even if the close caller drops
        // its future. Report failures only after all workers have settled.
        tokio::spawn(async move {
            let mut errors = Vec::new();
            for (index, worker) in workers.into_iter().enumerate() {
                if let Err(error) = worker.close().await {
                    errors.push(format!("worker {index}: {error:#}"));
                }
            }
            ensure!(
                errors.is_empty(),
                "REPL pool cleanup failed: {}",
                errors.join("; ")
            );
            Ok(())
        })
        .await
        .context("joining REPL pool cleanup supervisor")?
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Request<'a> {
    id: u64,
    source: &'a str,
    file_name: &'a str,
    prefix_source: &'static str,
    prefix_key: &'static str,
    audit_target: Option<&'a str>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct LeanReplResponse {
    pub id: u64,
    pub ok: bool,
    pub output: String,
    // Require all protocol fields: a different/older helper fails closed.
    pub trust_report: String,
    pub checkpoint_key: String,
    /// Measured by the pool, never accepted from the worker protocol.
    #[serde(skip)]
    pub queue_seconds: f64,
    #[serde(skip)]
    pub process_seconds: f64,
    #[serde(skip)]
    pub worker_startup_seconds: f64,
}

/// Normal proof budget exhaustion, distinct from malformed/closed transport.
#[derive(Debug)]
pub struct LeanReplRequestTimeout;
impl std::fmt::Display for LeanReplRequestTimeout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("REPL request timed out (UNKNOWN)")
    }
}
impl std::error::Error for LeanReplRequestTimeout {}

struct Job {
    bytes: Vec<u8>,
    id: u64,
    reply: oneshot::Sender<Result<LeanReplResponse>>,
}

/// One serial worker. A small fixed pool can dispatch with exclusive access to
/// each instance. No unbounded queue, implicit retry, or checkpoint reuse.
#[must_use = "call close().await to acknowledge process cleanup"]
pub struct LeanRepl {
    jobs: mpsc::Sender<Job>,
    stop: Option<oneshot::Sender<()>>,
    task: Option<JoinHandle<Result<()>>>,
    header: String,
    next_id: u64,
    limits: LeanReplLimits,
    admission_wait: Duration,
}
impl LeanRepl {
    /// `header` uses the conservative grammar: blank lines or `import A B`.
    /// Pass module identifiers exactly as used by existing ordinary checks.
    /// `lean_path` is explicit, e.g. the run-local support olean directory plus
    /// any inherited LEAN_PATH. No global environment variables are modified.
    pub async fn start(
        helper: LeanReplHelper,
        header: &str,
        lean_path: OsString,
        gate: &MachineGate,
        limits: LeanReplLimits,
    ) -> Result<Self> {
        let limits = limits.validate()?;
        let header = exact_header(header)?;
        // A private immutable base document per worker; the helper parses only
        // its import header. Never point it at a mutable candidate artifact.
        let base = Arc::new(new_directory(&helper.directory.0).await?);
        let document = base.0.join("base.lean");
        tokio::fs::write(&document, &header).await?;
        let lease = gate.acquire().await?;
        let admission_wait = lease.admission_wait();
        let mut command = Command::new("elan");
        command
            .arg("run")
            .arg(&helper.toolchain)
            .arg("lake")
            .arg("-d")
            .arg(&helper.repository)
            .arg("env")
            .arg(&helper.executable)
            .arg(&document)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("LEAN_PATH", lean_path);
        let (mut worker, ready) = Self::launch(
            command,
            lease,
            header,
            limits,
            admission_wait,
            Some((helper, base)),
        );
        match ready.await.context("REPL startup supervisor stopped")? {
            Ok(()) => Ok(worker),
            Err(error) => {
                // Startup errors are delivered only after kill+wait.
                let _ = worker.close_inner().await;
                Err(error)
            }
        }
    }

    fn launch(
        command: Command,
        lease: GateLease,
        header: String,
        limits: LeanReplLimits,
        admission_wait: Duration,
        keep: Option<(LeanReplHelper, Arc<BuildDirectory>)>,
    ) -> (Self, oneshot::Receiver<Result<()>>) {
        let (jobs, receiver) = mpsc::channel(1);
        let (stop, stopped) = oneshot::channel();
        let (ready, started) = oneshot::channel();
        let task = tokio::spawn(async move {
            let result = supervise(command, receiver, stopped, ready, limits).await;
            // Includes startup, idle lifetime, request cancellation and reaping.
            drop(lease);
            drop(keep);
            result
        });
        (
            Self {
                jobs,
                stop: Some(stop),
                task: Some(task),
                header,
                next_id: 1,
                limits,
                admission_wait,
            },
            started,
        )
    }

    pub fn admission_wait(&self) -> Duration {
        self.admission_wait
    }

    /// Timeout covers writing and reading, excludes gate admission. Dropping
    /// this future after enqueueing closes its reply channel, causing the entire
    /// worker process group to be killed and reaped. It is never reused.
    pub async fn check(
        &mut self,
        body: &str,
        file_name: &str,
        audit_target: &str,
    ) -> Result<LeanReplResponse> {
        let id = self.next_id;
        self.next_id = id.checked_add(1).context("REPL request id exhausted")?;
        self.check_with_id(body, file_name, audit_target, id).await
    }

    async fn check_with_id(
        &mut self,
        body: &str,
        file_name: &str,
        audit_target: &str,
        id: u64,
    ) -> Result<LeanReplResponse> {
        ensure!(
            !audit_target.is_empty(),
            "REPL proof requires an exact named audit target"
        );
        ensure!(
            self.header
                .len()
                .saturating_add(body.len())
                .saturating_add(file_name.len())
                .saturating_add(audit_target.len())
                <= self.limits.message_bytes,
            "REPL source exceeds message cap"
        );
        let source = format!("{}{body}", self.header);
        let request = Request {
            id,
            source: &source,
            file_name,
            prefix_source: "",
            prefix_key: "",
            audit_target: Some(audit_target),
        };
        let mut bytes = serde_json::to_vec(&request)?;
        bytes.push(b'\n');
        ensure!(
            bytes.len() <= self.limits.message_bytes,
            "REPL request exceeds message cap"
        );
        let (reply, response) = oneshot::channel();
        self.jobs
            .send(Job { bytes, id, reply })
            .await
            .context("REPL worker closed (idle expiry or transport failure)")?;
        let response = response
            .await
            .context("REPL worker stopped without a response")??;
        let trust = if response.ok {
            validate_target(&response.trust_report, audit_target)
        } else {
            Ok(())
        };
        if let Err(error) = trust {
            let cleanup = self.close_inner().await;
            return Err(error.context(format!("REPL trust response invalid; cleanup: {cleanup:?}")));
        }
        Ok(response)
    }

    pub async fn close(mut self) -> Result<()> {
        self.close_inner().await
    }
    async fn close_inner(&mut self) -> Result<()> {
        self.stop.take();
        match self.task.take() {
            Some(task) => task
                .await
                .context("joining REPL worker supervisor")?
                .context("REPL worker supervisor cleanup"),
            None => Ok(()),
        }
    }
}
impl Drop for LeanRepl {
    fn drop(&mut self) {
        self.stop.take();
    }
}

fn validate_target(report: &str, target: &str) -> Result<()> {
    let report: serde_json::Value = serde_json::from_str(report)?;
    let declarations = report.as_array().context("trust report must be an array")?;
    ensure!(
        declarations.len() == 1,
        "expected exactly one audited declaration"
    );
    ensure!(
        declarations[0].get("declaration").and_then(|v| v.as_str()) == Some(target),
        "trust report does not match exact requested declaration"
    );
    let axioms = declarations[0]
        .get("axioms")
        .and_then(|v| v.as_array())
        .context("missing audited axioms")?;
    for axiom in axioms {
        ensure!(
            matches!(
                axiom.as_str(),
                Some(
                    "propext"
                        | "Classical.choice"
                        | "Quot.sound"
                        | "Lean.ofReduceBool"
                        | "Lean.trustCompiler"
                )
            ),
            "unexpected axiom in trust report"
        );
    }
    Ok(())
}

fn exact_header(header: &str) -> Result<String> {
    for line in header.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut words = line.split_whitespace();
        ensure!(
            words.next() == Some("import"),
            "REPL header supports import lines only"
        );
        let modules: Vec<_> = words.collect();
        ensure!(
            !modules.is_empty()
                && modules
                    .iter()
                    .all(|name| name.split('.').all(|part| !part.is_empty()
                        && part.chars().enumerate().all(|(i, c)| c == '_'
                            || c.is_alphabetic()
                            || (i > 0 && (c.is_ascii_digit() || c == '\''))))),
            "unsupported module name in REPL header"
        );
    }
    // Always terminate the header, even for an empty import list.
    Ok(format!("{header}\n"))
}

async fn read_response(
    reader: &mut BufReader<ChildStdout>,
    cap: usize,
    expected_id: u64,
) -> Result<LeanReplResponse> {
    let mut line = Vec::new();
    loop {
        let available = reader.fill_buf().await?;
        ensure!(!available.is_empty(), "REPL stdout closed before response");
        let count = available
            .iter()
            .position(|&b| b == b'\n')
            .map_or(available.len(), |n| n + 1);
        ensure!(
            line.len().saturating_add(count) <= cap,
            "REPL response exceeds message cap"
        );
        let complete = available[count - 1] == b'\n';
        line.extend_from_slice(&available[..count]);
        reader.consume(count);
        if complete {
            break;
        }
    }
    let response: LeanReplResponse =
        serde_json::from_slice(&line).context("invalid REPL JSON response")?;
    ensure!(
        response.id == expected_id,
        "REPL response id mismatch: expected {expected_id}, got {}",
        response.id
    );
    ensure!(
        response.checkpoint_key.is_empty(),
        "unexpected REPL checkpoint"
    );
    if response.ok && expected_id != 0 {
        // Preserve the report string, but don't treat absent/malformed trust
        // evidence as success. The Lean helper enforces the axiom allowlist.
        let report: serde_json::Value =
            serde_json::from_str(&response.trust_report).context("invalid REPL trust report")?;
        ensure!(
            report.as_array().is_some_and(|items| !items.is_empty()),
            "empty REPL trust report"
        );
    }
    Ok(response)
}

async fn exchange(
    stdin: &mut ChildStdin,
    stdout: &mut BufReader<ChildStdout>,
    bytes: &[u8],
    id: u64,
    cap: usize,
) -> Result<LeanReplResponse> {
    stdin.write_all(bytes).await?;
    stdin.flush().await?;
    read_response(stdout, cap, id).await
}

async fn kill_reap(child: &mut Child) -> Result<()> {
    // Signal the group even if the direct child already exited; descendants may
    // still hold pipes. Always attempt wait, including when signaling fails.
    let group_result = match child
        .id()
        .and_then(|id| i32::try_from(id).ok())
        .and_then(rustix::process::Pid::from_raw)
    {
        Some(pid) => {
            match rustix::process::kill_process_group(pid, rustix::process::Signal::KILL) {
                Ok(()) | Err(rustix::io::Errno::SRCH) => Ok(()),
                Err(error) => Err(anyhow::Error::from(error)),
            }
        }
        None => Ok(()),
    };
    let direct_result = child.start_kill();
    let wait_result = child.wait().await;
    wait_result.context("reap REPL worker")?;
    // A worker may exit on its own before pool shutdown. Once wait confirms it
    // was reaped, a missing direct child is a completed cleanup, not a failed
    // experiment. Other kill errors still surface with their operation named.
    if let Err(error) = direct_result {
        if error.kind() != std::io::ErrorKind::NotFound {
            return Err(error).context("kill REPL worker");
        }
    }
    group_result.context("kill REPL process group")
}

async fn supervise(
    mut command: Command,
    mut jobs: mpsc::Receiver<Job>,
    mut stop: oneshot::Receiver<()>,
    ready: oneshot::Sender<Result<()>>,
    limits: LeanReplLimits,
) -> Result<()> {
    if !matches!(stop.try_recv(), Err(oneshot::error::TryRecvError::Empty)) {
        return Ok(());
    }
    command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true)
        .process_group(0);
    let mut child = match command.spawn() {
        Ok(child) => child,
        Err(error) => {
            let _ = ready.send(Err(error.into()));
            return Ok(());
        }
    };
    let mut stdin = child.stdin.take().expect("piped stdin");
    let mut stdout = BufReader::new(child.stdout.take().expect("piped stdout"));
    let mut stderr = child.stderr.take().expect("piped stderr");
    let stderr_task = tokio::spawn(async move {
        let mut retained = Vec::new();
        let mut buf = [0; 8192];
        loop {
            match stderr.read(&mut buf).await {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    let keep = n.min(limits.stderr_bytes - retained.len());
                    retained.extend_from_slice(&buf[..keep]);
                }
            }
        }
        retained
    });
    let startup = tokio::select! {
        biased;
        _ = &mut stop => Err(anyhow::anyhow!("REPL startup cancelled")),
        result = timeout(limits.startup_timeout, read_response(&mut stdout, limits.message_bytes, 0)) => {
            match result {
                Ok(Ok(response)) if response.ok && response.output == "ready" => Ok(()),
                Ok(Ok(response)) => Err(anyhow::anyhow!("REPL startup rejected: {}", response.output)),
                Ok(Err(error)) => Err(error),
                Err(_) => Err(anyhow::anyhow!("REPL startup timed out")),
            }
        }
    };
    // Errors are acknowledged only AFTER kill+wait. Successful readiness sends
    // ownership to the client; failure to deliver readiness cancels the worker.
    let mut startup_error = None;
    let mut pending = None;
    let mut transport_error = None;
    match startup {
        Err(error) => startup_error = Some((ready, error)),
        Ok(()) => {
            if ready.send(Ok(())).is_ok() {
                loop {
                    let job = tokio::select! {
                        biased;
                        _ = &mut stop => break,
                        result = timeout(limits.idle_timeout, jobs.recv()) => match result {
                            Ok(Some(job)) => job,
                            _ => break,
                        },
                    };
                    let mut job = job;
                    let result = tokio::select! {
                        biased;
                        _ = &mut stop => Err(anyhow::anyhow!("REPL request cancelled")),
                        _ = job.reply.closed() => Err(anyhow::anyhow!("REPL request future dropped")),
                        result = timeout(limits.request_timeout, exchange(&mut stdin, &mut stdout, &job.bytes, job.id, limits.message_bytes)) =>
                            result.unwrap_or_else(|_| Err(anyhow::Error::new(LeanReplRequestTimeout))),
                    };
                    match result {
                        Ok(response) => {
                            if job.reply.send(Ok(response)).is_err() {
                                break;
                            }
                        }
                        Err(error) => {
                            pending = Some(job.reply);
                            transport_error = Some(error);
                            break;
                        }
                    }
                }
            }
        }
    }
    let cleanup = kill_reap(&mut child).await;
    drop(stdin);
    drop(stdout);
    // Descendants with inherited pipes cannot delay lease release indefinitely.
    let mut stderr_task = stderr_task;
    let diagnostic = match timeout(Duration::from_secs(2), &mut stderr_task).await {
        Ok(Ok(bytes)) => String::from_utf8_lossy(&bytes).into_owned(),
        _ => {
            stderr_task.abort();
            let _ = stderr_task.await;
            String::new()
        }
    };
    if let Some((ready, error)) = startup_error {
        let _ = ready.send(Err(
            error.context(format!("Lean stderr: {diagnostic}; cleanup: {cleanup:?}"))
        ));
    }
    if let Some(reply) = pending {
        let error = transport_error.expect("pending transport error");
        let _ = reply.send(Err(
            error.context(format!("Lean stderr: {diagnostic}; cleanup: {cleanup:?}"))
        ));
    }
    cleanup
}

#[cfg(test)]
mod tests {
    use super::*;

    const READY: &str = "printf '%s\\n' '{\"id\":0,\"ok\":true,\"output\":\"ready\",\"trustReport\":\"\",\"checkpointKey\":\"\"}';";

    fn limits() -> LeanReplLimits {
        LeanReplLimits {
            startup_timeout: Duration::from_secs(2),
            request_timeout: Duration::from_millis(150),
            idle_timeout: Duration::from_millis(300),
            message_bytes: 4096,
            stderr_bytes: 256,
        }
    }

    async fn fixture(
        script: &str,
        limits: LeanReplLimits,
    ) -> (LeanRepl, MachineGate, Arc<BuildDirectory>) {
        let gate = MachineGate::lean(Some(1)).await.unwrap();
        let directory = Arc::new(new_directory(&std::env::temp_dir()).await.unwrap());
        let pid_file = directory.0.join("pid");
        let mut command = Command::new("/bin/sh");
        command
            .arg("-c")
            .arg(format!("printf '%s' $$ > \"$1\"; {script}"))
            .arg("fixture")
            .arg(&pid_file);
        let lease = gate.acquire().await.unwrap();
        let (worker, ready) =
            LeanRepl::launch(command, lease, "\n".into(), limits, Duration::ZERO, None);
        ready.await.unwrap().unwrap();
        (worker, gate, directory)
    }

    async fn assert_released(gate: &MachineGate, directory: &BuildDirectory) {
        let lease = timeout(Duration::from_secs(3), gate.acquire())
            .await
            .unwrap()
            .unwrap();
        let pid = tokio::fs::read_to_string(directory.0.join("pid"))
            .await
            .unwrap();
        assert!(
            !Path::new(&format!("/proc/{pid}")).exists(),
            "direct child not reaped"
        );
        assert_eq!(gate.snapshot().active, 1); // only our verification lease
        drop(lease);
    }

    #[tokio::test]
    async fn already_exited_worker_can_be_closed_and_reaped() {
        let (worker, gate, directory) = fixture(&format!("{READY} exit 0"), limits()).await;
        tokio::time::sleep(Duration::from_millis(50)).await;
        worker.close().await.unwrap();
        assert_released(&gate, &directory).await;
    }

    fn pool_fixture(workers: Vec<LeanRepl>) -> LeanReplPool {
        LeanReplPool {
            slots: Arc::new(Semaphore::new(POOL_SIZE)),
            workers: Arc::new(Mutex::new(workers)),
            admission_wait_seconds: 0.0,
            start_worker: Arc::new(|| {
                Box::pin(async { bail!("no fixture replacement configured") })
            }),
            next_request_id: AtomicU64::new(1),
            worker_count: POOL_SIZE as u32,
            key: None,
        }
    }

    /// Opt-in end-to-end smoke: exercise the manager metadata/key handshake,
    /// `LeanServerClient` framing, and one real Lean compilation. This is
    /// deliberately ignored so the normal in-process pool remains the default.
    #[tokio::test]
    #[ignore = "opt-in real Lean Unix-socket server smoke; zero APIs"]
    async fn opt_in_lean_server_client_real_lean_request() {
        let directory = new_directory(&std::env::temp_dir()).await.unwrap();
        let config = crate::runtime::lean_server::ServerConfig {
            directory: directory.0.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(10),
            message_timeout: Duration::from_secs(2),
            memory_max_bytes: None,
        };
        let manager = Manager::new(config).unwrap();
        let repository = std::env::current_dir().unwrap();
        let key = ServerKey::new(
            &repository,
            "v4.24.0",
            "real-lean-smoke",
            POOL_HEADER,
            "lean-server-smoke",
            env!("CARGO_PKG_VERSION"),
        )
        .unwrap();
        let source_path = directory.0.join("request.lean");
        let (listener, stop) = manager.publish(&key, std::process::id()).await.unwrap();
        let handler: Arc<dyn Fn(LeanRequest) -> Result<LeanResponse> + Send + Sync> =
            Arc::new(move |request| {
                std::fs::write(&source_path, &request.source)?;
                let output = std::process::Command::new("elan")
                    .args(["run", "v4.24.0", "lean"])
                    .arg(&source_path)
                    .env("GIT_CONFIG_GLOBAL", "/dev/null")
                    .output()?;
                let diagnostics = String::from_utf8_lossy(&output.stderr).into_owned();
                Ok(LeanResponse {
                    id: request.id,
                    ok: output.status.success(),
                    output: String::from_utf8_lossy(&output.stdout).into_owned(),
                    trust_report: "real Lean process; #print axioms supplied by caller".into(),
                    error: (!output.status.success()).then_some(diagnostics),
                })
            });
        let (server_stop, server_shutdown) = oneshot::channel();
        let server = tokio::spawn(crate::runtime::lean_server::serve(
            listener,
            manager.config(),
            handler,
            server_shutdown,
        ));
        // `publish` authenticates the metadata/socket pair before the request.
        manager.connect(&key).await.unwrap();
        let client = LeanServerClient::new(manager.clone(), key.clone());
        let response = client
            .check("example : True := by trivial\n", "smoke.lean", "True")
            .await
            .unwrap();
        assert!(response.ok);
        assert!(response.trust_report.contains("real Lean"));
        server_stop.send(()).unwrap();
        server.await.unwrap().unwrap();
        stop.send(()).unwrap();
        tokio::time::sleep(Duration::from_millis(10)).await;
        assert!(!manager.socket(&key).exists());
    }

    #[tokio::test]
    async fn cancelled_pool_request_reaps_worker_and_never_returns_it_to_pool() {
        let mut config = limits();
        config.request_timeout = Duration::from_secs(30);
        let (worker, gate, directory) =
            fixture(&format!("{READY} read request; sleep 30"), config).await;
        let pool = pool_fixture(vec![worker]);
        assert!(
            timeout(Duration::from_millis(50), pool.check("", "t.lean", "t"))
                .await
                .is_err()
        );
        assert_released(&gate, &directory).await;
        pool.close().await.unwrap();
        assert!(pool.workers.lock().unwrap().is_empty());
        assert!(pool.check("", "t.lean", "t").await.is_err());
    }

    #[tokio::test]
    async fn failed_pool_attempts_are_explicit_and_next_request_starts_fresh_worker() {
        for failure in ["sleep 30", "printf '%s\\n' 'not-json'; read request"] {
            let (worker, failed_gate, failed_directory) =
                fixture(&format!("{READY} read request; {failure}"), limits()).await;
            let mut pool = pool_fixture(vec![worker]);
            let starts = Arc::new(AtomicU64::new(0));
            let replacements = Arc::new(Mutex::new(Vec::new()));
            let started = starts.clone();
            let retained = replacements.clone();
            pool.start_worker = Arc::new(move || {
                let started = started.clone();
                let retained = retained.clone();
                Box::pin(async move {
                    started.fetch_add(1, Ordering::SeqCst);
                    let script = format!(
                        "{READY} read request; printf '%s\\n' '{{\"id\":2,\"ok\":true,\"output\":\"\",\"trustReport\":\"[{{\\\"declaration\\\":\\\"t\\\",\\\"axioms\\\":[]}}]\",\"checkpointKey\":\"\"}}'; read request"
                    );
                    let (worker, gate, directory) = fixture(&script, limits()).await;
                    retained.lock().unwrap().push((gate, directory));
                    Ok(worker)
                })
            });
            let error = pool
                .check("theorem t : True := .intro", "failed.lean", "t")
                .await
                .unwrap_err();
            assert!(
                format!("{error:#}").contains(if failure.starts_with("sleep") {
                    "timed out"
                } else {
                    "invalid REPL JSON"
                })
            );
            assert_eq!(
                starts.load(Ordering::SeqCst),
                0,
                "failed attempt was silently retried"
            );
            assert_released(&failed_gate, &failed_directory).await;
            let response = pool
                .check("theorem t : True := .intro", "fresh.lean", "t")
                .await
                .unwrap();
            assert!(response.ok && response.worker_startup_seconds > 0.0);
            assert_eq!(starts.load(Ordering::SeqCst), 1);
            pool.close().await.unwrap();
            let retained = std::mem::take(&mut *replacements.lock().unwrap());
            for (gate, directory) in retained {
                assert_released(&gate, &directory).await;
            }
        }
    }

    #[tokio::test]
    async fn pool_close_drains_all_workers_before_reporting_failure() {
        let (mut failed, gate_a, directory_a) =
            fixture(&format!("{READY} read request"), limits()).await;
        let task = failed.task.take().unwrap();
        failed.task = Some(tokio::spawn(async move {
            task.await??;
            bail!("injected cleanup failure")
        }));
        let (other, gate_b, directory_b) =
            fixture(&format!("{READY} read request"), limits()).await;
        let pool = pool_fixture(vec![failed, other]);
        let error = pool.close().await.unwrap_err();
        assert!(format!("{error:#}").contains("injected cleanup failure"));
        assert_released(&gate_a, &directory_a).await;
        assert_released(&gate_b, &directory_b).await;
        assert!(pool.check("", "t.lean", "t").await.is_err());
    }

    #[tokio::test]
    async fn cancelled_pool_close_still_drains_every_worker() {
        let (mut first, gate_a, directory_a) =
            fixture(&format!("{READY} read request"), limits()).await;
        let task = first.task.take().unwrap();
        let (resume, resumed) = oneshot::channel::<()>();
        first.task = Some(tokio::spawn(async move {
            task.await??;
            let _ = resumed.await;
            Ok(())
        }));
        let (other, gate_b, directory_b) =
            fixture(&format!("{READY} read request"), limits()).await;
        let pool = pool_fixture(vec![first, other]);
        assert!(
            timeout(Duration::from_millis(30), pool.close())
                .await
                .is_err()
        );
        drop(resume);
        assert_released(&gate_a, &directory_a).await;
        assert_released(&gate_b, &directory_b).await;
        assert!(pool.check("", "t.lean", "t").await.is_err());
    }

    #[test]
    fn protocol_and_exact_target_validation() {
        let request = Request {
            id: 7,
            source: "import Lean\ntheorem t : True := .intro",
            file_name: "proof.lean",
            prefix_source: "",
            prefix_key: "",
            audit_target: Some("t"),
        };
        let json = serde_json::to_value(request).unwrap();
        assert_eq!(json["prefixSource"], "");
        assert_eq!(json["prefixKey"], "");
        assert_eq!(json["auditTarget"], "t");
        assert_eq!(json["fileName"], "proof.lean");
        assert!(exact_header("import Lean\nimport A.B C_D").is_ok());
        assert!(exact_header("import Lean\naxiom x : False").is_err());
        assert!(exact_header("import Lean -- comment").is_err());
        assert!(validate_target(r#"[{"declaration":"t","axioms":[]}]"#, "t").is_ok());
        assert!(validate_target(r#"[{"declaration":"old","axioms":[]}]"#, "t").is_err());
        assert!(validate_target(r#"[{"declaration":"t","axioms":["sorryAx"]}]"#, "t").is_err());
        assert!(validate_target("[]", "t").is_err());
    }

    #[tokio::test]
    async fn timeout_reaps_before_error_and_releases_lease() {
        let script = format!("{READY} read request; sleep 30");
        let (mut worker, gate, directory) = fixture(&script, limits()).await;
        let error = worker
            .check("theorem t : True := .intro", "t.lean", "t")
            .await
            .unwrap_err();
        assert!(format!("{error:#}").contains("timed out"));
        assert!(error.is::<LeanReplRequestTimeout>());
        assert_released(&gate, &directory).await;
        assert!(worker.check("", "t.lean", "t").await.is_err());
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn dropped_request_kills_worker_without_waiting_for_request_timeout() {
        let mut config = limits();
        config.request_timeout = Duration::from_secs(30);
        let script = format!("{READY} read request; sleep 30");
        let (mut worker, gate, directory) = fixture(&script, config).await;
        assert!(
            timeout(Duration::from_millis(50), worker.check("", "t.lean", "t"))
                .await
                .is_err()
        );
        assert_released(&gate, &directory).await;
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn idle_worker_holds_lease_then_expires() {
        let (worker, gate, directory) = fixture(&format!("{READY} read request"), limits()).await;
        assert_eq!(gate.snapshot().active, 1);
        assert!(
            timeout(Duration::from_millis(30), gate.acquire())
                .await
                .is_err()
        );
        assert_released(&gate, &directory).await;
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn dropping_owner_reaps_and_releases() {
        let (worker, gate, directory) = fixture(&format!("{READY} read request"), limits()).await;
        drop(worker);
        assert_released(&gate, &directory).await;
    }

    #[tokio::test]
    async fn invalid_or_oversized_response_poison_worker() {
        for response in [
            "printf '%s\\n' 'not-json'",
            "i=0; while [ $i -lt 5000 ]; do printf x; i=$((i+1)); done",
            "printf '%s\\n' '{\"id\":99,\"ok\":false,\"output\":\"bad\",\"trustReport\":\"\",\"checkpointKey\":\"\"}'",
        ] {
            let (mut worker, gate, directory) = fixture(
                &format!("{READY} read request; {response}; sleep 30"),
                limits(),
            )
            .await;
            assert!(worker.check("", "t.lean", "t").await.is_err());
            assert_released(&gate, &directory).await;
            worker.close().await.unwrap();
        }
    }

    #[tokio::test]
    async fn stderr_flood_does_not_block_timeout() {
        let (mut worker, gate, directory) = fixture(&format!("{READY} read request; while :; do printf '012345678901234567890123456789' >&2; done"), limits()).await;
        assert!(worker.check("", "t.lean", "t").await.is_err());
        assert_released(&gate, &directory).await;
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn startup_timeout_is_reaped_before_acknowledgement() {
        let gate = MachineGate::lean(Some(1)).await.unwrap();
        let directory = new_directory(&std::env::temp_dir()).await.unwrap();
        let mut command = Command::new("/bin/sh");
        command
            .arg("-c")
            .arg("printf '%s' $$ > \"$1\"; sleep 30")
            .arg("fixture")
            .arg(directory.0.join("pid"));
        let mut config = limits();
        config.startup_timeout = Duration::from_millis(100);
        let (worker, ready) = LeanRepl::launch(
            command,
            gate.acquire().await.unwrap(),
            "\n".into(),
            config,
            Duration::ZERO,
            None,
        );
        assert!(ready.await.unwrap().is_err());
        assert_released(&gate, &directory).await;
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn cancellation_kills_descendants_in_worker_group() {
        let script =
            format!("{READY} read request; sleep 30 & printf '%s' $! > \"$1.child\"; wait");
        let (mut worker, gate, directory) = fixture(&script, limits()).await;
        assert!(worker.check("", "t.lean", "t").await.is_err());
        assert_released(&gate, &directory).await;
        let pid = tokio::fs::read_to_string(directory.0.join("pid.child"))
            .await
            .unwrap();
        // Orphan descendants are reaped by their subreaper/init, not by this
        // adapter. They must be dead; the direct worker itself was reaped above.
        if let Ok(stat) = tokio::fs::read_to_string(format!("/proc/{pid}/stat")).await {
            let state = stat
                .rsplit_once(')')
                .unwrap()
                .1
                .trim()
                .chars()
                .next()
                .unwrap();
            assert!(
                matches!(state, 'Z' | 'X'),
                "descendant still running: {stat}"
            );
        }
        worker.close().await.unwrap();
    }

    #[tokio::test]
    async fn wrong_successful_audit_target_closes_worker() {
        let script = format!(
            "{READY} read request; printf '%s\\n' '{{\"id\":1,\"ok\":true,\"output\":\"\",\"trustReport\":\"[{{\\\"declaration\\\":\\\"other\\\",\\\"axioms\\\":[]}}]\",\"checkpointKey\":\"\"}}'; read request"
        );
        let (mut worker, gate, directory) = fixture(&script, limits()).await;
        let error = worker.check("", "t.lean", "t").await.unwrap_err();
        assert!(format!("{error:#}").contains("exact requested declaration"));
        assert_released(&gate, &directory).await;
        assert!(worker.check("", "t.lean", "t").await.is_err());
        worker.close().await.unwrap();
    }

    #[tokio::test]
    #[ignore = "real local Lean compilation; set NLSPEC_REPL_TEST_REPOSITORY; zero APIs"]
    async fn real_lean_named_audit_and_request_isolation() {
        let repository = PathBuf::from(
            std::env::var_os("NLSPEC_REPL_TEST_REPOSITORY").expect("repository path"),
        );
        let scratch = new_directory(&std::env::temp_dir()).await.unwrap();
        let gate = MachineGate::lean(Some(1)).await.unwrap();
        let helper = LeanReplHelper::build(&repository, &scratch.0, &gate)
            .await
            .unwrap();
        let mut worker = LeanRepl::start(
            helper,
            "import Lean",
            OsString::new(),
            &gate,
            LeanReplLimits::default(),
        )
        .await
        .unwrap();
        let first = worker
            .check(
                "theorem isolated : True := by trivial",
                "first.lean",
                "isolated",
            )
            .await
            .unwrap();
        assert!(first.ok, "{}", first.output);
        // The same name succeeds again: no declaration state leaks from request 1.
        assert!(
            worker
                .check(
                    "theorem isolated : True := by trivial",
                    "second.lean",
                    "isolated"
                )
                .await
                .unwrap()
                .ok
        );
        let old = worker
            .check(
                "theorem other : True := by exact isolated",
                "third.lean",
                "other",
            )
            .await
            .unwrap();
        assert!(!old.ok, "previous declaration leaked");
        let missing = worker
            .check(
                "theorem other : True := by trivial",
                "missing.lean",
                "isolated",
            )
            .await
            .unwrap();
        assert!(!missing.ok, "missing exact target was accepted");
        let bad = worker
            .check(
                "theorem rejected : False := by sorry",
                "bad.lean",
                "rejected",
            )
            .await
            .unwrap();
        assert!(!bad.ok, "sorry accepted");
        let changed = worker
            .check(
                "import Std\ntheorem t : True := by trivial",
                "changed.lean",
                "t",
            )
            .await
            .unwrap();
        assert!(!changed.ok, "changed imports accepted");
        worker.close().await.unwrap();
        assert_eq!(gate.snapshot().active, 0);
    }
}
