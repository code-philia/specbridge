//! Exclusive local run store with immutable, atomically replaced JSON objects.
//! Atomically publishes and fsyncs each artifact and its immediate directory.
//! Newly created ancestor directories are not recursively fsynced; this is not a
//! guarantee of entire-hierarchy durability across power loss. Crashed processes
//! can leave a lease/temporary requiring operator inspection before recovery.
//! A production adapter should additionally bind this to the parent's budget/journal
//! transaction and shared admission gate; this does not create either one.
use super::{Store, StoredArtifact};
use anyhow::{Context, Result, bail, ensure};
use std::{
    path::{Path, PathBuf},
    sync::Arc,
};
use tokio::{fs, io::AsyncWriteExt};

pub struct FileStore {
    root: PathBuf,
    _lease: Arc<RunLease>,
    #[cfg(test)]
    sync_probe: SyncProbe,
}
impl FileStore {
    pub async fn acquire(root: impl Into<PathBuf>) -> Result<(Arc<RunLease>, Self)> {
        let root = root.into();
        fs::create_dir_all(&root).await?;
        let lease_path = root.join(".run-lease");
        let file = match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&lease_path)
            .await
        {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => bail!(
                "experiment output is leased by another process: {}",
                root.display()
            ),
            Err(error) => return Err(error.into()),
        };
        let mut lease = RunLease {
            path: lease_path,
            file: Some(file),
        };
        lease
            .file
            .as_mut()
            .expect("lease open")
            .write_all(format!("pid={}\n", std::process::id()).as_bytes())
            .await?;
        lease.file.as_mut().expect("lease open").sync_all().await?;
        let lease = Arc::new(lease);
        Ok((
            lease.clone(),
            Self {
                root,
                _lease: lease,
                #[cfg(test)]
                sync_probe: SyncProbe::default(),
            },
        ))
    }
    /// Every successful commit, including an identical retry, must cross both
    /// barriers. A visible hard link may be left by an interrupted prior commit.
    async fn sync_published(&self, path: &Path) -> Result<()> {
        let file = fs::File::open(path).await?;
        #[cfg(test)]
        self.sync_probe.file_barrier()?;
        file.sync_all()
            .await
            .with_context(|| format!("sync artifact {}", path.display()))?;
        let dir = fs::File::open(path.parent().expect("artifact parent")).await?;
        #[cfg(test)]
        self.sync_probe.directory_barrier()?;
        dir.sync_all()
            .await
            .with_context(|| format!("sync artifact directory {}", path.display()))?;
        Ok(())
    }
    fn path(&self, name: &str) -> Result<PathBuf> {
        ensure!(
            !name.is_empty()
                && name.split('/').all(|part| !part.is_empty()
                    && part != "."
                    && part != ".."
                    && part
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || "-_".contains(c))),
            "unsafe artifact name"
        );
        Ok(self.root.join(format!("{name}.json")))
    }
}
pub struct RunLease {
    path: PathBuf,
    file: Option<fs::File>,
}
impl Drop for RunLease {
    fn drop(&mut self) {
        self.file.take();
        let _ = std::fs::remove_file(&self.path);
    }
}
impl Store for FileStore {
    async fn load(&self, name: &str) -> Result<Option<StoredArtifact>> {
        let path = self.path(name)?;
        let bytes = match fs::read(&path).await {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e).with_context(|| format!("read {}", path.display())),
        };
        let value: StoredArtifact =
            serde_json::from_slice(&bytes).with_context(|| format!("decode {}", path.display()))?;
        Ok(Some(value))
    }
    async fn commit(&self, name: &str, artifact: &StoredArtifact) -> Result<()> {
        let path = self.path(name)?;
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).await?;
        }
        let bytes = serde_json::to_vec(artifact)?;
        match fs::read(&path).await {
            Ok(old) => {
                let previous: StoredArtifact =
                    serde_json::from_slice(&old).context("decode existing committed artifact")?;
                ensure!(
                    previous.binding == artifact.binding && previous.payload == artifact.payload,
                    "immutable artifact conflict: {name}"
                );
                return self.sync_published(&path).await;
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error).context("read existing artifact before commit"),
        }
        let tmp = path.with_extension(format!("json.tmp.{}", std::process::id()));
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .await
            .map_err(|error| {
                if error.kind() == std::io::ErrorKind::AlreadyExists {
                    std::io::Error::new(
                        std::io::ErrorKind::AlreadyExists,
                        "stale atomic-write temporary; inspect before retry",
                    )
                } else {
                    error
                }
            })
            .with_context(|| format!("create temporary for {}", path.display()))?;
        let result: Result<()> = async {
            file.write_all(&bytes).await?;
            file.flush().await?;
            file.sync_all().await?;
            drop(file);
            match fs::hard_link(&tmp, &path).await {
                Ok(()) => {}
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
                    let old: StoredArtifact = serde_json::from_slice(&fs::read(&path).await?)
                        .context("decode concurrent immutable commit")?;
                    ensure!(
                        old.binding == artifact.binding && old.payload == artifact.payload,
                        "concurrent immutable artifact conflict: {name}"
                    );
                }
                Err(error) => {
                    return Err(error).context("atomically publish committed artifact");
                }
            }
            fs::remove_file(&tmp).await?;
            self.sync_published(&path).await
        }
        .await;
        if result.is_err() {
            let _ = fs::remove_file(&tmp).await;
        }
        result
    }
}

/// Faults are injected immediately before the real durability barriers, after
/// publication. Test-only per-store state avoids process-global interference.
#[cfg(test)]
#[derive(Default)]
struct SyncProbe {
    fail_file: std::sync::atomic::AtomicBool,
    fail_directory: std::sync::atomic::AtomicBool,
    file_attempts: std::sync::atomic::AtomicUsize,
    directory_attempts: std::sync::atomic::AtomicUsize,
}
#[cfg(test)]
impl SyncProbe {
    fn file_barrier(&self) -> Result<()> {
        use std::sync::atomic::Ordering::SeqCst;
        self.file_attempts.fetch_add(1, SeqCst);
        ensure!(
            !self.fail_file.swap(false, SeqCst),
            "injected published file sync failure"
        );
        Ok(())
    }
    fn directory_barrier(&self) -> Result<()> {
        use std::sync::atomic::Ordering::SeqCst;
        self.directory_attempts.fetch_add(1, SeqCst);
        ensure!(
            !self.fail_directory.swap(false, SeqCst),
            "injected published directory sync failure"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::method::workflow::Binding;
    use serde_json::Value;
    #[tokio::test]
    async fn identical_retry_repeats_failed_publication_durability_barriers() {
        use std::sync::atomic::Ordering::SeqCst;
        let root =
            std::env::temp_dir().join(format!("specbridge-paper-sync-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root).await;
        let (lease, store) = FileStore::acquire(&root).await.unwrap();
        let artifact = StoredArtifact {
            binding: Binding {
                identity: serde_json::json!({"run": 1}),
                predecessor: Value::Null,
            },
            payload: serde_json::json!({"endpoint": "candidate"}),
        };
        // Publication succeeds, but its directory durability acknowledgement fails.
        store.sync_probe.fail_directory.store(true, SeqCst);
        assert!(
            store
                .commit("endpoint", &artifact)
                .await
                .unwrap_err()
                .to_string()
                .contains("directory sync failure")
        );
        assert!(store.load("endpoint").await.unwrap().is_some());
        assert_eq!(store.sync_probe.file_attempts.load(SeqCst), 1);
        assert_eq!(store.sync_probe.directory_attempts.load(SeqCst), 1);
        // Identical bytes must NOT shortcut the file barrier on retry.
        store.sync_probe.fail_file.store(true, SeqCst);
        assert!(
            store
                .commit("endpoint", &artifact)
                .await
                .unwrap_err()
                .to_string()
                .contains("file sync failure")
        );
        assert_eq!(store.sync_probe.file_attempts.load(SeqCst), 2);
        assert_eq!(store.sync_probe.directory_attempts.load(SeqCst), 1);
        // Nor may identical bytes shortcut the directory barrier.
        store.sync_probe.fail_directory.store(true, SeqCst);
        assert!(
            store
                .commit("endpoint", &artifact)
                .await
                .unwrap_err()
                .to_string()
                .contains("directory sync failure")
        );
        assert_eq!(store.sync_probe.file_attempts.load(SeqCst), 3);
        assert_eq!(store.sync_probe.directory_attempts.load(SeqCst), 2);
        store.commit("endpoint", &artifact).await.unwrap();
        assert_eq!(store.sync_probe.file_attempts.load(SeqCst), 4);
        assert_eq!(store.sync_probe.directory_attempts.load(SeqCst), 3);
        drop(store);
        drop(lease);
        fs::remove_dir_all(root).await.unwrap();
    }
    #[tokio::test]
    async fn lease_excludes_second_owner_and_store_is_immutable() {
        let root =
            std::env::temp_dir().join(format!("specbridge-paper-store-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root).await;
        let (lease, store) = FileStore::acquire(&root).await.unwrap();
        assert!(FileStore::acquire(&root).await.is_err());
        let artifact = StoredArtifact {
            binding: Binding {
                identity: serde_json::json!({"config":1}),
                predecessor: Value::Null,
            },
            payload: serde_json::json!({"value":"durable"}),
        };
        store.commit("nested/checkpoint", &artifact).await.unwrap();
        assert_eq!(
            store
                .load("nested/checkpoint")
                .await
                .unwrap()
                .unwrap()
                .payload,
            artifact.payload
        );
        assert!(
            store
                .commit(
                    "nested/checkpoint",
                    &StoredArtifact {
                        payload: serde_json::json!({}),
                        ..artifact.clone()
                    }
                )
                .await
                .is_err()
        );
        assert!(store.load("../escape").await.is_err());
        drop(lease);
        assert!(FileStore::acquire(&root).await.is_err());
        drop(store);
        let (_lease, _) = FileStore::acquire(&root).await.unwrap();
        fs::remove_dir_all(&root).await.unwrap();
    }
}
