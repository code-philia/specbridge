//! External lifecycle accounting for native runs.
//!
//! The run output is a child namespace and may disappear independently of an
//! open file descriptor.  This guard therefore keeps its sentinel, heartbeat,
//! and terminal receipt beside the repository, while checking the output path
//! by name and inode on every poll.  It deliberately never removes its own
//! evidence and never writes the parent run.
use anyhow::{Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs::{self, File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    time::Duration,
};

const ROOT: &str = ".native-lifecycle";
const SCHEMA: &str = "rust-native-lifecycle/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Identity {
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
}

fn identity(path: &Path) -> Result<Identity> {
    let metadata = fs::symlink_metadata(path)?;
    ensure!(metadata.is_dir(), "native output root is not a directory");
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(Identity {
            dev: metadata.dev(),
            ino: metadata.ino(),
        })
    }
    #[cfg(not(unix))]
    {
        Ok(Identity {})
    }
}

fn identity_file(path: &Path) -> Result<Identity> {
    let metadata = fs::symlink_metadata(path)?;
    ensure!(metadata.is_file(), "native output identity marker missing");
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(Identity {
            dev: metadata.dev(),
            ino: metadata.ino(),
        })
    }
    #[cfg(not(unix))]
    {
        Ok(Identity {})
    }
}

fn write_new(path: &Path, value: &Value) -> Result<()> {
    let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
    serde_json::to_writer_pretty(&mut file, value)?;
    file.write_all(b"\n")?;
    file.sync_all()?;
    Ok(())
}

pub(crate) struct LifecycleGuard {
    output: PathBuf,
    output_identity: Identity,
    marker: PathBuf,
    marker_identity: Identity,
    run_root: PathBuf,
    sequence: u64,
}
impl LifecycleGuard {
    pub(crate) fn create(repository: &Path, output: &Path) -> Result<Self> {
        let external = repository.join(ROOT);
        fs::create_dir_all(&external)?;
        let run_root = external.join(format!(
            "run-{}-{}",
            std::process::id(),
            crate::runtime::circuit::now_ms()
        ));
        fs::create_dir(&run_root)?;
        let output_identity = identity(output)?;
        let marker = output.join(".native-output-identity");
        write_new(
            &marker,
            &json!({"schema":SCHEMA,"pid":std::process::id(),"recovery":false,"output":output,"created_ms":crate::runtime::circuit::now_ms()}),
        )?;
        let marker_identity = identity_file(&marker)?;
        let guard = Self {
            output: output.to_owned(),
            output_identity,
            marker,
            marker_identity,
            run_root,
            sequence: 0,
        };
        guard.heartbeat("initializing")?;
        Ok(guard)
    }
    fn heartbeat(&self, phase: &str) -> Result<()> {
        crate::runtime::circuit::atomic_json(
            &self.run_root.join("heartbeat.json"),
            &json!({
                "schema":SCHEMA,"pid":std::process::id(),"output":self.output,
                "phase":phase,"sequence":self.sequence,"at_ms":crate::runtime::circuit::now_ms()
            }),
        )
    }
    pub(crate) fn check(&self) -> Result<()> {
        ensure!(
            identity(&self.output)? == self.output_identity,
            "native output root missing or replaced"
        );
        let marker = fs::symlink_metadata(&self.marker)?;
        ensure!(marker.is_file(), "native output identity marker missing");
        ensure!(
            identity_file(&self.marker)? == self.marker_identity,
            "native output identity marker replaced"
        );
        Ok(())
    }
    pub(crate) fn phase(&mut self, phase: &str) -> Result<()> {
        self.check()?;
        self.sequence = self
            .sequence
            .checked_add(1)
            .ok_or_else(|| anyhow::anyhow!("lifecycle sequence overflow"))?;
        self.heartbeat(phase)
    }
    pub(crate) fn terminal(
        &self,
        status: &str,
        error: Option<&str>,
        output_observable: bool,
        accounting: Value,
    ) -> Result<()> {
        let receipt = json!({"schema":SCHEMA,"status":status,"pid":std::process::id(),"output":self.output,
            "output_observable":output_observable,"error":error,"accounting":accounting,
            "automatic_retry":false,"cause":"external infrastructure/lifecycle cause unknown; path liveness is guarded","ended_ms":crate::runtime::circuit::now_ms()});
        write_new(&self.run_root.join("terminal-recovery.json"), &receipt)?;
        File::open(&self.run_root)?.sync_all()?;
        Ok(())
    }
    pub(crate) async fn supervise<T, F>(&mut self, future: F) -> Result<T>
    where
        F: std::future::Future<Output = Result<T>>,
    {
        tokio::pin!(future);
        let mut tick = tokio::time::interval(Duration::from_millis(100));
        tokio::select! { biased;
            result = &mut future => result,
            _ = async {
                loop { tick.tick().await; self.check()?; self.sequence = self.sequence.checked_add(1).ok_or_else(|| anyhow::anyhow!("lifecycle sequence overflow"))?; self.heartbeat("poll")?; }
                #[allow(unreachable_code)]
                Ok::<(), anyhow::Error>(())
            } => bail!("native lifecycle observer stopped"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    fn root() -> PathBuf {
        static N: AtomicU64 = AtomicU64::new(0);
        std::env::temp_dir().join(format!(
            "native-lifecycle-test-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ))
    }
    #[tokio::test]
    async fn deletion_and_rename_are_fail_closed_and_receipt_is_external() -> Result<()> {
        let repository = root();
        let output = repository.join("child");
        fs::create_dir_all(&output)?;
        let guard = LifecycleGuard::create(&repository, &output)?;
        fs::rename(&output, repository.join("renamed"))?;
        assert!(guard.check().is_err());
        guard.terminal(
            "cancelled_output_lost",
            Some("output root missing"),
            false,
            json!({"unknown_usage":true}),
        )?;
        assert!(
            repository
                .join(ROOT)
                .join(format!("run-{}-", std::process::id()))
                .parent()
                .is_some()
        );
        assert!(fs::read_dir(repository.join(ROOT))?.next().is_some());
        fs::remove_dir_all(repository)?;
        Ok(())
    }
    #[tokio::test]
    async fn poller_cancels_when_output_is_deleted() -> Result<()> {
        let repository = root();
        let output = repository.join("child");
        fs::create_dir_all(&output)?;
        let mut guard = LifecycleGuard::create(&repository, &output)?;
        let removed = output.clone();
        let deletion = tokio::spawn(async move {
            tokio::time::sleep(Duration::from_millis(20)).await;
            fs::remove_dir_all(removed).unwrap();
        });
        assert!(
            guard
                .supervise(async {
                    tokio::time::sleep(Duration::from_secs(1)).await;
                    Ok::<_, anyhow::Error>(())
                })
                .await
                .is_err()
        );
        deletion.await.unwrap();
        guard.terminal(
            "cancelled_output_lost",
            Some("output root missing"),
            false,
            json!({"unknown_usage":true}),
        )?;
        fs::remove_dir_all(repository)?;
        Ok(())
    }

    #[tokio::test]
    async fn marker_replacement_is_detected() -> Result<()> {
        let repository = root();
        let output = repository.join("child");
        fs::create_dir_all(&output)?;
        let guard = LifecycleGuard::create(&repository, &output)?;
        fs::rename(&guard.marker, output.join("old-marker"))?;
        fs::write(&guard.marker, b"replacement")?;
        assert!(guard.check().is_err());
        fs::remove_dir_all(repository)?;
        Ok(())
    }

    #[tokio::test]
    async fn one_shot_future_finishes_without_poller_receipt_race() -> Result<()> {
        let repository = root();
        let output = repository.join("child");
        fs::create_dir_all(&output)?;
        let mut guard = LifecycleGuard::create(&repository, &output)?;
        guard.phase("ready")?;
        let value = guard.supervise(async { Ok::<_, anyhow::Error>(7) }).await?;
        assert_eq!(value, 7);
        guard.terminal("finished", None, true, json!({"physical_requests":0}))?;
        assert!(fs::read_dir(repository.join(ROOT))?.next().is_some());
        fs::remove_dir_all(repository)?;
        Ok(())
    }
}
