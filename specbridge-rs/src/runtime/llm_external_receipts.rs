//! Durable child accounting. Never discovers or imports parent receipts.
use super::Call;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::hash_map::DefaultHasher,
    fs::{self, File, OpenOptions},
    hash::{Hash, Hasher},
    io::Write,
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
};

#[derive(Clone)]
pub(super) struct ExternalReceipts {
    inner: Arc<Inner>,
}
struct Inner {
    directory: PathBuf,
    output: PathBuf,
    identity: (u64, u64),
    marker: Option<Vec<u8>>,
    coordinator: Vec<u8>,
    lost: AtomicBool,
    lock: Mutex<()>,
}
fn identity(path: &Path) -> Result<(u64, u64)> {
    let metadata = fs::symlink_metadata(path)?;
    ensure!(
        metadata.is_dir() && !metadata.file_type().is_symlink(),
        "output identity lost"
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok((metadata.dev(), metadata.ino()))
    }
    #[cfg(not(unix))]
    {
        anyhow::bail!("durable physical receipts require filesystem identity support")
    }
}
impl ExternalReceipts {
    pub(super) fn open(repository: &Path, output: &Path) -> Result<Self> {
        let repository = repository
            .canonicalize()
            .context("external receipt repository canonicalize")?;
        let output = output
            .canonicalize()
            .context("external receipt output canonicalize")?;
        let external = repository.join(".native-lifecycle");
        ensure!(
            !external.starts_with(&output) && !output.starts_with(&external),
            "external receipts must be outside the output tree"
        );
        if external.exists() {
            ensure!(
                !fs::symlink_metadata(&external)?.file_type().is_symlink(),
                "external namespace is a symlink"
            );
        }
        fs::create_dir_all(&external).context("external receipt namespace create")?;
        File::open(&repository)
            .context("external receipt repository sync")?
            .sync_all()?;
        let mut hash = DefaultHasher::new();
        output.hash(&mut hash);
        let run = external.join(format!("child-{:016x}", hash.finish()));
        fs::create_dir(&run)
            .context("child lifecycle coordinator collision; explicit recovery required")?;
        File::open(&external)?.sync_all()?;
        let directory = run.join("physical-calls");
        fs::create_dir(&directory).context("external receipt physical directory")?;
        let output_identity = identity(&output)?;
        let marker = fs::read(output.join(".native-output-identity")).ok();
        let mut coordinator = serde_json::to_vec(
            &json!({"schema":"native-child-coordinator/v1","pid":std::process::id(),"run_id":run.file_name(),"output":output,"identity":output_identity,"marker":marker.as_ref().map(|bytes| serde_json::from_slice::<Value>(bytes)).transpose()?}),
        )?;
        publish(&run.join("coordinator.json"), &coordinator, true)?;
        coordinator.push(b'\n');
        File::open(&run)?.sync_all()?;
        Ok(Self {
            inner: Arc::new(Inner {
                directory,
                output,
                identity: output_identity,
                marker,
                coordinator,
                lost: AtomicBool::new(false),
                lock: Mutex::new(()),
            }),
        })
    }
    pub(super) fn check(&self) -> Result<()> {
        let result = (|| {
            ensure!(
                !self.inner.lost.load(Ordering::SeqCst),
                "child lifecycle lost"
            );
            ensure!(
                identity(&self.inner.output)? == self.inner.identity,
                "child output replaced"
            );
            if let Some(marker) = &self.inner.marker {
                ensure!(
                    fs::read(self.inner.output.join(".native-output-identity"))? == *marker,
                    "child coordinator marker replaced"
                );
            }
            ensure!(
                fs::read(
                    self.inner
                        .directory
                        .parent()
                        .unwrap()
                        .join("coordinator.json")
                )? == self.inner.coordinator,
                "external coordinator replaced"
            );
            Ok(())
        })();
        if result.is_err() {
            self.inner.lost.store(true, Ordering::SeqCst);
        }
        result
    }
    pub(super) async fn wait_lost(&self) -> anyhow::Error {
        loop {
            if let Err(error) = self.check() {
                return error;
            }
            tokio::time::sleep(std::time::Duration::from_millis(10)).await;
        }
    }
    fn path(&self, logical: &str, format: Option<u8>, attempt: u32) -> Result<PathBuf> {
        ensure!(
            !logical.is_empty()
                && logical
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-'),
            "invalid opaque logical id"
        );
        let format = format.unwrap_or(1);
        let name = if attempt <= 3 {
            let ordinal = u32::from(format - 1) * 3 + attempt;
            format!("{logical}-{ordinal}.json")
        } else {
            format!("{logical}-format{format}-transport{attempt}.json")
        };
        Ok(self.inner.directory.join(name))
    }
    fn row(&self, call: &Call) -> Result<Value> {
        let mut value = serde_json::to_value(call)?;
        value["run_id"] = json!(self.inner.directory.parent().unwrap().file_name());
        Ok(value)
    }
    pub(super) fn create(&self, call: &Call) -> Result<PendingReceipt> {
        self.check()?;
        let path = self.path(
            &call.logical_request_id,
            call.format_attempt,
            call.transport_attempt,
        )?;
        let value = self.row(call)?;
        let _lock = self.inner.lock.lock().unwrap();
        publish(&path, &serde_json::to_vec_pretty(&value)?, true)?;
        Ok(PendingReceipt {
            store: self.clone(),
            path,
            value,
        })
    }
    pub(super) fn transition(&self, call: &Call) -> Result<()> {
        let path = self.path(
            &call.logical_request_id,
            call.format_attempt,
            call.transport_attempt,
        )?;
        let _lock = self.inner.lock.lock().unwrap();
        let prior: Value = serde_json::from_slice(&fs::read(&path)?)?;
        ensure!(
            prior["status"] == "in_flight" || prior["status"] == call.status,
            "receipt already terminal"
        );
        publish(&path, &serde_json::to_vec_pretty(&self.row(call)?)?, false)
    }
    pub(super) fn format_outcome(
        &self,
        logical: &str,
        format: Option<u8>,
        attempt: u32,
        status: &str,
        diagnostic: Option<&str>,
    ) -> Result<()> {
        let path = self.path(logical, format, attempt)?;
        let _lock = self.inner.lock.lock().unwrap();
        let mut value: Value = serde_json::from_slice(&fs::read(&path)?)?;
        ensure!(
            value["status"] == "api_ok",
            "format outcome requires successful API receipt"
        );
        value["format_status"] = json!(status);
        value["parse_diagnostic"] = json!(diagnostic);
        publish(&path, &serde_json::to_vec_pretty(&value)?, false)
    }
    pub(super) fn mark_interrupted(&self) -> Result<()> {
        let _lock = self.inner.lock.lock().unwrap();
        for entry in fs::read_dir(&self.inner.directory)? {
            let path = entry?.path();
            if path.extension().and_then(|s| s.to_str()) != Some("json") {
                continue;
            }
            let value: Value = serde_json::from_slice(&fs::read(&path)?)?;
            unknown(&path, value)?;
        }
        Ok(())
    }
}
/// Cancellation drops this handle even when its enclosing async future is aborted.
pub(super) struct PendingReceipt {
    store: ExternalReceipts,
    path: PathBuf,
    value: Value,
}
impl Drop for PendingReceipt {
    fn drop(&mut self) {
        let _lock = self.store.inner.lock.lock().unwrap();
        if let Ok(bytes) = fs::read(&self.path) {
            if let Ok(value) = serde_json::from_slice::<Value>(&bytes) {
                let _ = unknown(&self.path, value);
            }
        } else {
            let _ = unknown(&self.path, self.value.clone());
        }
    }
}
fn unknown(path: &Path, mut value: Value) -> Result<()> {
    if value["status"] == "in_flight" {
        value["status"] = "interrupted_unknown".into();
        value["ended_ms"] = json!(crate::runtime::circuit::now_ms());
        publish(path, &serde_json::to_vec_pretty(&value)?, false)?;
    }
    Ok(())
}
fn publish(path: &Path, bytes: &[u8], create: bool) -> Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let temporary = path.with_extension(format!(
        "tmp-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let result = (|| {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temporary)?;
        file.write_all(bytes)?;
        file.write_all(b"\n")?;
        file.sync_all()?;
        if create {
            fs::hard_link(&temporary, path)?;
            fs::remove_file(&temporary)?;
        } else {
            fs::rename(&temporary, path)?;
        }
        File::open(path.parent().context("missing receipt parent")?)?.sync_all()?;
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    result
}

#[cfg(test)]
#[path = "llm_external_receipts_tests.rs"]
mod tests;
