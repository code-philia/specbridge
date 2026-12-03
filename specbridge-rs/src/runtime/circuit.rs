//! Persistent experiment circuit, shared by Rust roles/processes. Never auto-resets.
use anyhow::{Result, bail, ensure};
use rustix::fs::{FlockOperation, flock};
use serde::{Deserialize, Serialize};
use std::{
    collections::VecDeque,
    fs::{File, OpenOptions},
    future::Future,
    io::Write,
    path::{Path, PathBuf},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Policy {
    pub window: usize,
    pub minimum: usize,
    pub failure_percent: usize,
}
impl Default for Policy {
    fn default() -> Self {
        Self {
            window: 20,
            minimum: 10,
            failure_percent: 10,
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Outcome {
    pub ok: bool,
    pub http_status: Option<u16>,
    pub kind: String,
    pub settled_ms: u128,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct State {
    pub schema: String,
    pub policy: Policy,
    pub settled: u64,
    pub recent: VecDeque<Outcome>,
    pub latched: bool,
    pub triggered_ms: Option<u128>,
}
impl State {
    pub fn failure_rate(&self) -> f64 {
        self.recent.iter().filter(|r| !r.ok).count() as f64 / self.recent.len().max(1) as f64
    }
}
#[derive(Clone, Debug)]
pub struct Circuit {
    directory: PathBuf,
}
pub fn now_ms() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis()
}
pub fn atomic_json(path: &Path, value: &impl Serialize) -> Result<()> {
    let parent = path
        .parent()
        .ok_or_else(|| anyhow::anyhow!("missing artifact parent"))?;
    std::fs::create_dir_all(parent)?;
    let temporary = path.with_extension(format!("tmp-{}-{}", std::process::id(), now_ms()));
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)?;
    serde_json::to_writer_pretty(&mut f, value)?;
    f.write_all(b"\n")?;
    f.sync_all()?;
    std::fs::rename(temporary, path)?;
    File::open(parent)?.sync_all()?;
    Ok(())
}
impl Circuit {
    pub async fn open(directory: impl AsRef<Path>, policy: Policy) -> Result<Self> {
        ensure!(
            policy.minimum > 0
                && policy.minimum <= policy.window
                && policy.window <= 10000
                && (1..=100).contains(&policy.failure_percent),
            "invalid API circuit policy"
        );
        let directory = directory.as_ref().to_path_buf();
        tokio::fs::create_dir_all(&directory).await?;
        let this = Self {
            directory: directory.canonicalize()?,
        };
        let worker = this.clone();
        tokio::task::spawn_blocking(move || {
            worker.locked(|path| {
                if path.exists() {
                    let state: State = serde_json::from_reader(File::open(path)?)?;
                    ensure!(
                        state.schema == "rust-api-circuit/v1" && state.policy == policy,
                        "circuit identity/policy changed"
                    );
                } else {
                    atomic_json(
                        path,
                        &State {
                            schema: "rust-api-circuit/v1".into(),
                            policy,
                            settled: 0,
                            recent: VecDeque::new(),
                            latched: false,
                            triggered_ms: None,
                        },
                    )?;
                }
                Ok(())
            })
        })
        .await??;
        Ok(this)
    }
    pub fn path(&self) -> PathBuf {
        self.directory.join("api-circuit.json")
    }
    fn locked<T>(&self, operation: impl FnOnce(&Path) -> Result<T>) -> Result<T> {
        let lock = OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(self.directory.join("api-circuit.lock"))?;
        flock(&lock, FlockOperation::LockExclusive)?;
        let result = operation(&self.path());
        flock(&lock, FlockOperation::Unlock)?;
        result
    }
    pub async fn state(&self) -> Result<State> {
        let this = self.clone();
        tokio::task::spawn_blocking(move || {
            this.locked(|path| Ok(serde_json::from_reader(File::open(path)?)?))
        })
        .await?
    }
    pub async fn check(&self) -> Result<()> {
        if self.state().await?.latched {
            bail!(
                "api_circuit_open: failure rate exceeded; experiment paused, no automatic recovery"
            )
        }
        Ok(())
    }
    pub async fn settle(&self, ok: bool, http_status: Option<u16>, kind: &str) -> Result<State> {
        let this = self.clone();
        let kind = kind.to_owned();
        // Await the durable settlement even if this caller is cancelled. The blocking
        // worker owns all state; it can neither reference credentials nor lose a lock.
        tokio::task::spawn_blocking(move || {
            this.locked(|path| {
                let mut state: State = serde_json::from_reader(File::open(path)?)?;
                state.settled += 1;
                state.recent.push_back(Outcome {
                    ok,
                    http_status,
                    kind,
                    settled_ms: now_ms(),
                });
                while state.recent.len() > state.policy.window {
                    state.recent.pop_front();
                }
                let failures = state.recent.iter().filter(|r| !r.ok).count();
                if state.recent.len() >= state.policy.minimum
                    && failures * 100 > state.recent.len() * state.policy.failure_percent
                    && !state.latched
                {
                    state.latched = true;
                    state.triggered_ms = Some(now_ms());
                }
                atomic_json(path, &state)?;
                Ok(state)
            })
        })
        .await?
    }
    pub async fn wait_open(&self) -> anyhow::Error {
        loop {
            match self.check().await {
                Ok(()) => tokio::time::sleep(Duration::from_millis(100)).await,
                Err(e) => return e,
            }
        }
    }
    /// Root supervision prevents per-task exception handling from bypassing a trip.
    pub async fn supervise<T>(&self, work: impl Future<Output = Result<T>>) -> Result<T> {
        self.check().await?;
        tokio::pin!(work);
        tokio::select! { biased; error = self.wait_open() => Err(error), result = &mut work => { self.check().await?; result } }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn root(label: &str) -> PathBuf {
        std::env::temp_dir().join(format!(
            "nlspec-rust-circuit-{label}-{}-{}",
            std::process::id(),
            now_ms()
        ))
    }
    #[tokio::test]
    async fn strict_threshold_window_and_persistent_latch() -> Result<()> {
        let dir = root("threshold");
        let c = Circuit::open(&dir, Policy::default()).await?;
        for _ in 0..9 {
            c.settle(true, Some(200), "http").await?;
        }
        c.settle(false, Some(504), "http").await?;
        c.check().await?;
        let state = c.settle(false, Some(429), "http").await?;
        assert!(state.latched);
        assert_eq!(state.recent.len(), 11);
        assert!(
            Circuit::open(&dir, Policy::default())
                .await?
                .check()
                .await
                .is_err()
        );
        for _ in 0..20 {
            c.settle(true, Some(200), "http").await?;
        }
        assert!(c.state().await?.latched);
        assert_eq!(c.state().await?.recent.len(), 20);
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }
    #[tokio::test]
    async fn independent_instances_share_state_and_cancel_root() -> Result<()> {
        let dir = root("shared");
        let a = Circuit::open(&dir, Policy::default()).await?;
        let b = Circuit::open(&dir, Policy::default()).await?;
        let other = tokio::spawn(async move {
            for _ in 0..10 {
                b.settle(false, Some(504), "http").await?;
            }
            Ok::<_, anyhow::Error>(())
        });
        assert!(
            a.supervise(async { std::future::pending::<Result<()>>().await })
                .await
                .is_err()
        );
        other.await??;
        assert_eq!(a.state().await?.settled, 10);
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }
    #[test]
    fn child_settles_five_api_errors() -> Result<()> {
        let Some(directory) = std::env::var_os("NLSPEC_TEST_RUST_CIRCUIT") else {
            return Ok(());
        };
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?
            .block_on(async move {
                let circuit = Circuit::open(PathBuf::from(directory), Policy::default()).await?;
                for _ in 0..5 {
                    circuit.settle(false, Some(504), "http").await?;
                }
                Ok(())
            })
    }
    #[tokio::test]
    async fn separate_processes_share_the_same_persistent_latch() -> Result<()> {
        let dir = root("processes");
        let circuit = Circuit::open(&dir, Policy::default()).await?;
        let exe = std::env::current_exe()?;
        let mut children = vec![];
        for _ in 0..2 {
            children.push(
                tokio::process::Command::new(&exe)
                    .arg("--exact")
                    .arg("runtime::circuit::tests::child_settles_five_api_errors")
                    .env("NLSPEC_TEST_RUST_CIRCUIT", &dir)
                    .stdout(std::process::Stdio::null())
                    .spawn()?,
            );
        }
        for child in &mut children {
            ensure!(
                child.wait().await?.success(),
                "offline circuit child failed"
            );
        }
        let state = circuit.state().await?;
        assert_eq!(state.settled, 10);
        assert!(state.latched);
        assert!(circuit.check().await.is_err());
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }
    #[tokio::test]
    async fn rolling_recent_outage_trips_after_a_long_success_history() -> Result<()> {
        let dir = root("rolling");
        let c = Circuit::open(&dir, Policy::default()).await?;
        for _ in 0..50 {
            c.settle(true, Some(200), "http").await?;
        }
        c.settle(false, Some(504), "http").await?;
        c.settle(false, Some(504), "http").await?;
        c.check().await?;
        assert!(c.settle(false, Some(504), "http").await?.latched);
        std::fs::remove_dir_all(dir)?;
        Ok(())
    }
}
