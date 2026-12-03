//! Auditable cross-process Lean server transport.
//!
//! This module is deliberately backend-neutral: the native experiment can put its
//! existing persistent worker pool behind `serve`, while callers use `Manager`.
//! The wire request keeps the complete theorem/source/audit fields; this layer
//! never interprets or removes `#print axioms`.
use anyhow::{Context, Result, anyhow, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};
use tokio::{
    io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader},
    net::{UnixListener, UnixStream},
    sync::{Semaphore, oneshot},
    time::timeout,
};

pub const PROTOCOL_VERSION: u32 = 1;
const MAX_FRAME: usize = 16 * 1024 * 1024;

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ServerKey {
    pub repository: String,
    pub lean_toolchain: String,
    pub lean_path_hash: String,
    pub import_header: String,
    pub helper_identity: String,
    pub build_identity: String,
    pub protocol_version: u32,
}
impl ServerKey {
    pub fn new(
        repository: &Path,
        lean_toolchain: impl Into<String>,
        lean_path_hash: impl Into<String>,
        import_header: impl Into<String>,
        helper_identity: impl Into<String>,
        build_identity: impl Into<String>,
    ) -> Result<Self> {
        let repository = std::fs::canonicalize(repository)
            .with_context(|| format!("canonicalizing repository {}", repository.display()))?;
        Ok(Self {
            repository: repository.to_string_lossy().into_owned(),
            lean_toolchain: lean_toolchain.into(),
            lean_path_hash: lean_path_hash.into(),
            import_header: import_header.into(),
            helper_identity: helper_identity.into(),
            build_identity: build_identity.into(),
            protocol_version: PROTOCOL_VERSION,
        })
    }
    pub fn from_built_support(
        repository: &Path,
        toolchain: &str,
        lean_path: &std::ffi::OsStr,
        header: &str,
        helper_source: &[u8],
        executable: &Path,
        support: &[PathBuf],
    ) -> Result<Self> {
        fn hash(bytes: &[u8]) -> String {
            Sha256::digest(bytes)
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect()
        }
        let artifacts = support
            .iter()
            .map(|path| {
                let path = path.canonicalize()?;
                let digest = hash(&std::fs::read(&path)?);
                Ok((path, digest))
            })
            .collect::<Result<Vec<_>>>()?;
        let path_identity = serde_json::to_vec(&(lean_path.as_encoded_bytes(), artifacts))?;
        Self::new(
            repository,
            toolchain,
            hash(&path_identity),
            header,
            hash(helper_source),
            hash(&std::fs::read(executable)?),
        )
    }
    pub fn digest(&self) -> String {
        let bytes = serde_json::to_vec(self).expect("ServerKey is serializable");
        let mut hash = Sha256::new();
        hash.update(bytes);
        hash.finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }
}

#[derive(Clone, Debug)]
pub struct ServerConfig {
    pub directory: PathBuf,
    pub max_workers: usize,
    pub request_timeout: Duration,
    pub message_timeout: Duration,
    /// None means no memory limit was requested. An unbounded explicit value is rejected.
    pub memory_max_bytes: Option<u64>,
}
impl ServerConfig {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            (1..=256).contains(&self.max_workers),
            "worker count must be 1..=256"
        );
        ensure!(
            !self.request_timeout.is_zero() && !self.message_timeout.is_zero(),
            "timeouts must be positive"
        );
        if let Some(bytes) = self.memory_max_bytes {
            ensure!(bytes > 0, "memory limit must be bounded and positive");
        }
        Ok(())
    }
    pub fn socket(&self, key: &ServerKey) -> PathBuf {
        self.directory
            .join(format!("l-{}.sock", &key.digest()[..32]))
    }
    fn metadata(&self, key: &ServerKey) -> PathBuf {
        self.directory
            .join(format!("l-{}.json", &key.digest()[..32]))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanRequest {
    pub id: String,
    pub theorem: String,
    pub source: String,
    pub audit_target: String,
    pub polarity: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanResponse {
    pub id: String,
    pub ok: bool,
    pub output: String,
    pub trust_report: String,
    pub error: Option<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
struct Metadata {
    protocol_version: u32,
    key: ServerKey,
    pid: u32,
    socket: String,
}

async fn frame(stream: &mut UnixStream, bytes: &[u8], limit: Duration) -> Result<Vec<u8>> {
    ensure!(bytes.len() <= MAX_FRAME, "message exceeds frame limit");
    timeout(limit, async {
        stream.write_all(bytes).await?;
        stream.write_all(b"\n").await?;
        stream.flush().await
    })
    .await
    .context("message write timeout")??;
    let reader = BufReader::new(stream);
    let mut out = Vec::new();
    timeout(
        limit,
        reader
            .take((MAX_FRAME + 1) as u64)
            .read_until(b'\n', &mut out),
    )
    .await
    .context("message read timeout")??;
    ensure!(
        out.len() <= MAX_FRAME && out.last() == Some(&b'\n'),
        "invalid or oversized response frame"
    );
    out.pop();
    Ok(out)
}

pub async fn request(
    config: &ServerConfig,
    key: &ServerKey,
    request: &LeanRequest,
) -> Result<LeanResponse> {
    config.validate()?;
    let mut stream = UnixStream::connect(config.socket(key))
        .await
        .context("connecting Lean server")?;
    let bytes = serde_json::to_vec(request)?;
    let response = frame(&mut stream, &bytes, config.message_timeout).await?;
    let response: LeanResponse =
        serde_json::from_slice(&response).context("decoding Lean server response")?;
    ensure!(
        response.id == request.id,
        "Lean server response id mismatch"
    );
    Ok(response)
}

pub type Handler = Arc<dyn Fn(LeanRequest) -> Result<LeanResponse> + Send + Sync>;

#[cfg(target_os = "linux")]
fn peer_uid_is_current(peer_uid: rustix::process::Uid) -> bool {
    peer_uid == rustix::process::geteuid()
}

/// Serve one socket until the shutdown signal. Handler is expected to call the
/// existing persistent Lean pool and to return the exact audit report.
pub async fn serve(
    listener: UnixListener,
    config: ServerConfig,
    handler: Handler,
    mut shutdown: oneshot::Receiver<()>,
) -> Result<()> {
    config.validate()?;
    let workers = Arc::new(Semaphore::new(config.max_workers));
    let mut connections = tokio::task::JoinSet::new();
    loop {
        // Reap finished connections while the server is still accepting work. This keeps
        // completed task records from accumulating during long-lived serving, without
        // changing admission, request, or shutdown behavior.
        while let Some(result) = connections.try_join_next() {
            result.context("Lean server connection task failed")?;
        }
        let permit = tokio::select! {
            _ = &mut shutdown => break,
            permit = workers.clone().acquire_owned() => permit?,
        };
        tokio::select! {
            _ = &mut shutdown => break,
            accepted = listener.accept() => {
                let (mut stream, _) = accepted?;
                #[cfg(target_os = "linux")]
                let peer_is_allowed = rustix::net::sockopt::socket_peercred(&stream)
                    .map(|credentials| peer_uid_is_current(credentials.uid))
                    .unwrap_or(false);
                #[cfg(not(target_os = "linux"))]
                let peer_is_allowed = false;
                if !peer_is_allowed {
                    drop(stream);
                    drop(permit);
                    continue;
                }
                let handler = handler.clone();
                let timeout_limit = config.message_timeout;
                let request_limit = config.request_timeout;
                connections.spawn(async move {
                    let reader = BufReader::new(&mut stream);
                    let mut line = Vec::new();
                    let read = timeout(timeout_limit, reader.take((MAX_FRAME + 1) as u64).read_until(b'\n', &mut line)).await;
                    if !matches!(read, Ok(Ok(_))) || line.len() > MAX_FRAME || line.last() != Some(&b'\n') { return; }
                    line.pop();
                    let request = match serde_json::from_slice::<LeanRequest>(&line) {
                        Ok(request) => request,
                        Err(error) => {
                            let response = LeanResponse { id: String::new(), ok: false, output: String::new(), trust_report: String::new(), error: Some(error.to_string()) };
                            if let Ok(mut bytes) = serde_json::to_vec(&response) { bytes.push(b'\n'); let _ = timeout(timeout_limit, stream.write_all(&bytes)).await; }
                            return;
                        }
                    };
                    let id = request.id.clone();
                    let job = tokio::task::spawn_blocking(move || {
                        let _permit = permit;
                        (handler)(request)
                    });
                    let response = match timeout(request_limit, job).await {
                        Ok(Ok(Ok(response))) => response,
                        error => LeanResponse { id, ok: false, output: String::new(), trust_report: String::new(), error: Some(match error {
                            Ok(Ok(Err(e))) => e.to_string(),
                            Ok(Err(e)) => e.to_string(),
                            Err(_) => "Lean server request timed out".into(),
                            Ok(Ok(Ok(_))) => unreachable!(),
                        }) },
                    };
                    if let Ok(mut bytes) = serde_json::to_vec(&response) { if bytes.len() <= MAX_FRAME { bytes.push(b'\n'); let _ = timeout(timeout_limit, stream.write_all(&bytes)).await; } }
                });
            }
        }
    }
    while let Some(result) = connections.join_next().await {
        result.context("Lean server connection task failed")?;
    }
    Ok(())
}

async fn remove_if_same_file(path: PathBuf, expected: (u64, u64)) {
    let Ok(metadata) = tokio::fs::symlink_metadata(&path).await else {
        return;
    };
    if (metadata.dev(), metadata.ino()) == expected {
        let _ = tokio::fs::remove_file(path).await;
    }
}

#[derive(Clone)]
pub struct Manager {
    config: ServerConfig,
}
impl Manager {
    pub fn new(config: ServerConfig) -> Result<Self> {
        config.validate()?;
        std::fs::create_dir_all(&config.directory)?;
        Ok(Self { config })
    }
    pub fn socket(&self, key: &ServerKey) -> PathBuf {
        self.config.socket(key)
    }
    pub fn config(&self) -> ServerConfig {
        self.config.clone()
    }
    pub async fn connect(&self, key: &ServerKey) -> Result<()> {
        let metadata = self.config.metadata(key);
        let bytes = tokio::fs::read(&metadata)
            .await
            .context("missing server metadata")?;
        let stored: Metadata = serde_json::from_slice(&bytes).context("invalid server metadata")?;
        ensure!(
            stored.protocol_version == PROTOCOL_VERSION && stored.key == *key,
            "server key mismatch; refusing reuse"
        );
        UnixStream::connect(self.socket(key))
            .await
            .context("server metadata is stale")?;
        Ok(())
    }
    /// Atomically publishes metadata after the listener is bound. Existing
    /// metadata is never overwritten unless it is provably stale.
    pub async fn publish(
        &self,
        key: &ServerKey,
        pid: u32,
    ) -> Result<(UnixListener, oneshot::Sender<()>)> {
        let socket = self.socket(key);
        let metadata = self.config.metadata(key);
        if socket.exists() || metadata.exists() {
            if !metadata.exists() {
                bail!("refusing unsafe reuse: socket exists without authenticated metadata");
            }
            self.connect(key)
                .await
                .map_err(|e| anyhow!("refusing unsafe reuse: {e}"))?;
            bail!("server already running")
        }
        let listener = UnixListener::bind(&socket)?;
        let socket_metadata = std::fs::symlink_metadata(&socket)?;
        let socket_identity = (socket_metadata.dev(), socket_metadata.ino());
        let tmp = metadata.with_extension(format!("json.{}.tmp", std::process::id()));
        let record = serde_json::to_vec(&Metadata {
            protocol_version: PROTOCOL_VERSION,
            key: key.clone(),
            pid,
            socket: socket.to_string_lossy().into_owned(),
        })?;
        tokio::fs::write(&tmp, record).await?;
        tokio::fs::rename(&tmp, &metadata).await?;
        let metadata_metadata = std::fs::symlink_metadata(&metadata)?;
        let metadata_identity = (metadata_metadata.dev(), metadata_metadata.ino());
        let (tx, rx) = oneshot::channel();
        let cleanup_socket = socket.clone();
        let cleanup_metadata = metadata.clone();
        tokio::spawn(async move {
            let _ = rx.await;
            remove_if_same_file(cleanup_socket, socket_identity).await;
            remove_if_same_file(cleanup_metadata, metadata_identity).await;
        });
        Ok((listener, tx))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
    #[test]
    fn peer_uid_policy_accepts_only_current_user() {
        let current = rustix::process::geteuid();
        let other_raw = if current.as_raw() == u32::MAX {
            0
        } else {
            current.as_raw() + 1
        };
        assert!(peer_uid_is_current(current));
        assert!(!peer_uid_is_current(rustix::process::Uid::from_raw(
            other_raw
        )));
    }

    fn tempdir() -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "ls-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&path).unwrap();
        path
    }
    fn key(dir: &Path, header: &str) -> ServerKey {
        ServerKey::new(dir, "v4.0", "support", header, "helper", "build").unwrap()
    }
    #[test]
    fn key_is_stable_and_header_sensitive() {
        let d = tempdir();
        assert_eq!(key(&d, "import A").digest(), key(&d, "import A").digest());
        assert_ne!(key(&d, "import A").digest(), key(&d, "import B").digest());
    }
    #[tokio::test]
    async fn framing_round_trip_and_message_timeout() {
        let d = tempdir();
        let config = ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_millis(20),
            memory_max_bytes: None,
        };
        let path = d.join("frame.sock");
        let listener = UnixListener::bind(&path).unwrap();
        tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await.unwrap();
            let mut line = Vec::new();
            BufReader::new(&mut stream)
                .read_until(b'\n', &mut line)
                .await
                .unwrap();
            stream.write_all(b"{\"ok\":true}\n").await.unwrap();
        });
        let mut stream = UnixStream::connect(path).await.unwrap();
        assert_eq!(
            frame(&mut stream, b"{\"x\":1}", config.message_timeout)
                .await
                .unwrap(),
            b"{\"ok\":true}"
        );

        let path = d.join("slow.sock");
        let listener = UnixListener::bind(&path).unwrap();
        tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await.unwrap();
            let mut line = Vec::new();
            BufReader::new(&mut stream)
                .read_until(b'\n', &mut line)
                .await
                .unwrap();
            tokio::time::sleep(Duration::from_millis(50)).await;
            let _ = stream.write_all(b"late\n").await;
        });
        let mut stream = UnixStream::connect(path).await.unwrap();
        assert!(
            frame(&mut stream, b"x", config.message_timeout)
                .await
                .is_err()
        );
    }

    #[tokio::test]
    async fn truncated_response_is_rejected() {
        let d = tempdir();
        let path = d.join("truncated.sock");
        let listener = UnixListener::bind(&path).unwrap();
        tokio::spawn(async move {
            let (mut stream, _) = listener.accept().await.unwrap();
            let mut line = Vec::new();
            BufReader::new(&mut stream)
                .read_until(b'\n', &mut line)
                .await
                .unwrap();
            stream.write_all(b"partial").await.unwrap();
        });
        let mut stream = UnixStream::connect(path).await.unwrap();
        assert!(
            frame(&mut stream, b"x", Duration::from_secs(1))
                .await
                .is_err()
        );
    }

    #[tokio::test]
    async fn valid_stale_metadata_is_not_reused_or_removed() {
        let d = tempdir();
        let m = Manager::new(ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: None,
        })
        .unwrap();
        let k = key(&d, "import A");
        let metadata = m.config.metadata(&k);
        tokio::fs::write(
            &metadata,
            serde_json::to_vec(&Metadata {
                protocol_version: PROTOCOL_VERSION,
                key: k.clone(),
                pid: 1,
                socket: m.socket(&k).to_string_lossy().into_owned(),
            })
            .unwrap(),
        )
        .await
        .unwrap();
        assert!(m.connect(&k).await.is_err());
        assert!(m.publish(&k, 1).await.is_err());
        assert!(metadata.exists());
    }

    #[tokio::test]
    async fn metadata_key_mismatch_is_rejected() {
        let d = tempdir();
        let m = Manager::new(ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: None,
        })
        .unwrap();
        let requested = key(&d, "import A");
        let wrong = key(&d, "import B");
        let metadata = d.join(format!("l-{}.json", &requested.digest()[..32]));
        tokio::fs::write(
            metadata,
            serde_json::to_vec(&Metadata {
                protocol_version: PROTOCOL_VERSION,
                key: wrong,
                pid: 1,
                socket: "wrong".into(),
            })
            .unwrap(),
        )
        .await
        .unwrap();
        let error = m.connect(&requested).await.unwrap_err().to_string();
        assert!(error.contains("key mismatch"));
    }

    #[tokio::test]
    async fn stale_metadata_is_not_reused() {
        let d = tempdir();
        let m = Manager::new(ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: Some(1024),
        })
        .unwrap();
        let k = key(&d, "import A");
        tokio::fs::write(&d.join(format!("l-{}.json", &k.digest()[..32])), b"{}")
            .await
            .unwrap();
        assert!(m.connect(&k).await.is_err());
    }
    #[tokio::test]
    async fn shutdown_drains_in_flight_request() {
        let d = tempdir();
        let config = ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: None,
        };
        let socket = config.socket(&key(&d, "import A"));
        let listener = UnixListener::bind(&socket).unwrap();
        let (started_tx, started_rx) = std::sync::mpsc::channel();
        let handler: Handler = Arc::new(move |request| {
            started_tx.send(()).unwrap();
            std::thread::sleep(Duration::from_millis(80));
            Ok(LeanResponse {
                id: request.id,
                ok: true,
                output: "done".into(),
                trust_report: "checked".into(),
                error: None,
            })
        });
        let (shutdown_tx, shutdown_rx) = oneshot::channel();
        let mut server = tokio::spawn(serve(listener, config.clone(), handler, shutdown_rx));
        let client = tokio::spawn(async move {
            let mut stream = UnixStream::connect(socket).await.unwrap();
            let request = LeanRequest {
                id: "in-flight".into(),
                theorem: "True".into(),
                source: "example : True := by trivial".into(),
                audit_target: "True".into(),
                polarity: "positive".into(),
            };
            let bytes = serde_json::to_vec(&request).unwrap();
            frame(&mut stream, &bytes, Duration::from_secs(1))
                .await
                .unwrap()
        });
        tokio::task::spawn_blocking(move || started_rx.recv_timeout(Duration::from_secs(1)))
            .await
            .unwrap()
            .unwrap();
        shutdown_tx.send(()).unwrap();
        assert!(
            tokio::time::timeout(Duration::from_millis(10), &mut server)
                .await
                .is_err()
        );
        let response: LeanResponse = serde_json::from_slice(&client.await.unwrap()).unwrap();
        assert!(response.ok);
        assert_eq!(response.output, "done");
        server.await.unwrap().unwrap();
    }

    #[tokio::test]
    async fn shutdown_does_not_remove_replaced_socket_or_metadata() {
        let d = tempdir();
        let m = Manager::new(ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: None,
        })
        .unwrap();
        let k = key(&d, "import A");
        let (_listener, stop) = m.publish(&k, 1).await.unwrap();
        let socket = m.socket(&k);
        let metadata = m.config.metadata(&k);

        std::fs::remove_file(&socket).unwrap();
        UnixListener::bind(&socket).unwrap();
        let metadata_guard = std::fs::File::open(&metadata).unwrap();
        std::fs::remove_file(&metadata).unwrap();
        std::fs::write(&metadata, b"replacement").unwrap();

        stop.send(()).unwrap();
        tokio::time::sleep(Duration::from_millis(10)).await;
        assert!(socket.exists());
        assert_eq!(std::fs::read(metadata).unwrap(), b"replacement");
        drop(metadata_guard);
    }

    #[tokio::test]
    async fn shutdown_removes_only_socket_metadata() {
        let d = tempdir();
        let m = Manager::new(ServerConfig {
            directory: d.clone(),
            max_workers: 1,
            request_timeout: Duration::from_secs(1),
            message_timeout: Duration::from_secs(1),
            memory_max_bytes: Some(1024),
        })
        .unwrap();
        let k = key(&d, "import A");
        let (_l, stop) = m.publish(&k, 1).await.unwrap();
        assert!(m.socket(&k).exists());
        stop.send(()).unwrap();
        tokio::time::sleep(Duration::from_millis(10)).await;
        assert!(!m.socket(&k).exists());
        assert!(!d.join(format!("l-{}.json", &k.digest()[..32])).exists());
    }
}
