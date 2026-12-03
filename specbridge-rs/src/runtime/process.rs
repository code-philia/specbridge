//! Native Tokio subprocesses with bounded binary output and a reaping supervisor.
//! No model/Lean integration, shell interpolation, process-tree claim, or LLM gate.
//! Requires an active Tokio runtime; keep it alive until cancellation is reaped.

use std::{
    ffi::OsString,
    io,
    path::PathBuf,
    process::{ExitStatus, Stdio},
    time::Duration,
};
use tokio::{
    io::AsyncReadExt,
    process::{Child, Command},
    sync::oneshot,
    task::JoinHandle,
    time::{Instant, sleep_until},
};

/// Validated runner limits. Each stream retains at most `output_bytes` bytes;
/// excess bytes are drained/discarded to avoid pipe deadlock. After child exit,
/// pipe draining is bounded separately (descendants may inherit open pipes).
#[derive(Debug, Clone, Copy)]
pub struct ProcessLimits {
    timeout: Duration,
    drain_timeout: Duration,
    output_bytes: usize,
}
impl ProcessLimits {
    pub fn new(
        timeout: Duration,
        drain_timeout: Duration,
        output_bytes: usize,
    ) -> Result<Self, &'static str> {
        if timeout.is_zero() || drain_timeout.is_zero() {
            return Err("timeouts must be positive");
        }
        if output_bytes == 0 || output_bytes > 16 * 1024 * 1024 {
            return Err("per-stream capture limit must be 1..=16 MiB");
        }
        if Instant::now().checked_add(timeout).is_none()
            || Instant::now().checked_add(drain_timeout).is_none()
        {
            return Err("timeout exceeds monotonic clock range");
        }
        Ok(Self {
            timeout,
            drain_timeout,
            output_bytes,
        })
    }
    pub fn timeout(self) -> Duration {
        self.timeout
    }
    pub fn drain_timeout(self) -> Duration {
        self.drain_timeout
    }
    pub fn output_bytes(self) -> usize {
        self.output_bytes
    }
}

/// No deserialization of OS command data; construction requires validated limits.
/// Arguments are passed directly to Command, not parsed as shell source.
#[derive(Debug)]
pub struct ProcessSpec {
    program: PathBuf,
    args: Vec<OsString>,
    limits: ProcessLimits,
    environment: Vec<(OsString, OsString)>,
    own_process_group: bool,
}
impl ProcessSpec {
    pub fn new(program: impl Into<PathBuf>, limits: ProcessLimits) -> Result<Self, &'static str> {
        let program = program.into();
        if program.as_os_str().is_empty() {
            return Err("program must not be empty");
        }
        Ok(Self {
            program,
            args: Vec::new(),
            limits,
            environment: vec![],
            own_process_group: false,
        })
    }
    pub fn arg(mut self, arg: impl Into<OsString>) -> Self {
        self.args.push(arg.into());
        self
    }
    pub fn env(mut self, key: impl Into<OsString>, value: impl Into<OsString>) -> Self {
        self.environment.push((key.into(), value.into()));
        self
    }
    pub fn own_process_group(mut self) -> Self {
        self.own_process_group = true;
        self
    }
    pub fn program(&self) -> &std::path::Path {
        &self.program
    }
    pub fn args(&self) -> &[OsString] {
        &self.args
    }
    pub fn limits(&self) -> ProcessLimits {
        self.limits
    }
}

#[derive(Debug, Default)]
pub struct CapturedStream {
    bytes: Vec<u8>,
    truncated: bool,
    eof: bool,
}
impl CapturedStream {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub fn truncated(&self) -> bool {
        self.truncated
    }
    /// False means pipe did not reach EOF before drain deadline/error.
    pub fn eof(&self) -> bool {
        self.eof
    }
    fn push(&mut self, bytes: &[u8], limit: usize) {
        let keep = bytes.len().min(limit - self.bytes.len());
        self.bytes.extend_from_slice(&bytes[..keep]);
        self.truncated |= keep < bytes.len();
    }
}
#[derive(Debug, Default)]
pub struct CapturedOutput {
    stdout: CapturedStream,
    stderr: CapturedStream,
}
impl CapturedOutput {
    pub fn stdout(&self) -> &CapturedStream {
        &self.stdout
    }
    pub fn stderr(&self) -> &CapturedStream {
        &self.stderr
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProcessErrorStage {
    Spawn,
    ReadStdout,
    ReadStderr,
    Wait,
    Kill,
    Supervisor,
}
#[derive(Debug)]
pub struct ProcessError {
    stage: ProcessErrorStage,
    source: io::Error,
    output: CapturedOutput,
}
impl ProcessError {
    pub fn stage(&self) -> ProcessErrorStage {
        self.stage
    }
    pub fn output(&self) -> &CapturedOutput {
        &self.output
    }
}
impl std::fmt::Display for ProcessError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "process {:?}: {}", self.stage, self.source)
    }
}
impl std::error::Error for ProcessError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

#[derive(Debug)]
pub enum ProcessOutcome {
    /// ExitStatus preserves nonzero exits and Unix signals without conflation.
    Exited {
        status: ExitStatus,
        output: CapturedOutput,
    },
    TimedOut {
        output: CapturedOutput,
    },
    Cancelled {
        output: CapturedOutput,
    },
    Error(ProcessError),
}

/// Owns a supervisor, not the child. Dropping the handle or cancelling `wait()`
/// signals the supervisor to kill+wait; it is intentionally not aborted. Explicit
/// `cancel(); wait().await` is the acknowledged/reaped cancellation path. Runtime
/// shutdown cannot promise async reaping; kill_on_drop is a last-resort fallback.
#[must_use]
pub struct ProcessHandle {
    cancel: Option<oneshot::Sender<()>>,
    task: Option<JoinHandle<ProcessOutcome>>,
}
impl ProcessHandle {
    pub fn cancel(&mut self) {
        if let Some(cancel) = self.cancel.take() {
            let _ = cancel.send(());
        }
    }
    pub async fn wait(mut self) -> ProcessOutcome {
        // Keep the guard self alive across await so dropping this future cancels.
        let result = self.task.as_mut().expect("supervisor task exists").await;
        self.task.take();
        match result {
            Ok(outcome) => outcome,
            Err(error) => failure(
                ProcessErrorStage::Supervisor,
                io::Error::other(error),
                CapturedOutput::default(),
            ),
        }
    }
}
impl Drop for ProcessHandle {
    fn drop(&mut self) {
        self.cancel();
    }
}

/// Launch a local process supervisor. This API provides no shared admission gate.
pub fn spawn(spec: ProcessSpec) -> ProcessHandle {
    spawn_owned(spec, None)
}

/// The supervisor owns admission until kill+wait finishes, including cancellation.
pub fn spawn_admitted(spec: ProcessSpec, lease: crate::runtime::gate::GateLease) -> ProcessHandle {
    spawn_owned(spec, Some(lease))
}
fn spawn_owned(spec: ProcessSpec, lease: Option<crate::runtime::gate::GateLease>) -> ProcessHandle {
    let (cancel, receiver) = oneshot::channel();
    let task = tokio::spawn(async move {
        let outcome = supervise(spec, receiver).await;
        drop(lease);
        outcome
    });
    ProcessHandle {
        cancel: Some(cancel),
        task: Some(task),
    }
}

fn failure(stage: ProcessErrorStage, source: io::Error, output: CapturedOutput) -> ProcessOutcome {
    ProcessOutcome::Error(ProcessError {
        stage,
        source,
        output,
    })
}
enum Stop {
    Exit(ExitStatus),
    Timeout,
    Cancel,
    Error(ProcessErrorStage, io::Error),
}

async fn kill_and_reap(
    child: &mut Child,
    own_group: bool,
) -> Result<(), (ProcessErrorStage, io::Error)> {
    // Even when signaling fails, always attempt wait/reap before returning error.
    #[cfg(unix)]
    if own_group {
        if let Some(pid) = child
            .id()
            .and_then(|pid| i32::try_from(pid).ok())
            .and_then(rustix::process::Pid::from_raw)
        {
            let _ = rustix::process::kill_process_group(pid, rustix::process::Signal::KILL);
        }
    }
    let kill = child.start_kill();
    let wait = child.wait().await;
    wait.map_err(|error| (ProcessErrorStage::Wait, error))?;
    kill.map_err(|error| (ProcessErrorStage::Kill, error))
}

async fn supervise(spec: ProcessSpec, mut cancel: oneshot::Receiver<()>) -> ProcessOutcome {
    // A handle cancelled before first scheduling does not start a physical process.
    if !matches!(cancel.try_recv(), Err(oneshot::error::TryRecvError::Empty)) {
        return ProcessOutcome::Cancelled {
            output: CapturedOutput::default(),
        };
    }
    let deadline = Instant::now() + spec.limits.timeout;
    let mut command = Command::new(&spec.program);
    command
        .args(&spec.args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true);
    command.envs(spec.environment.iter().cloned());
    #[cfg(unix)]
    if spec.own_process_group {
        command.process_group(0);
    }
    let mut child = match command.spawn() {
        Ok(child) => child,
        Err(error) => return failure(ProcessErrorStage::Spawn, error, CapturedOutput::default()),
    };
    let mut stdout = child.stdout.take().expect("piped stdout");
    let mut stderr = child.stderr.take().expect("piped stderr");
    let mut output = CapturedOutput::default();
    let mut out_buf = [0u8; 8192];
    let mut err_buf = [0u8; 8192];
    let stop = loop {
        tokio::select! {
            // Bias control paths so continuous pipe traffic cannot starve deadlines.
            biased;
            _ = &mut cancel => break Stop::Cancel,
            _ = sleep_until(deadline) => break Stop::Timeout,
            status = child.wait() => break match status { Ok(status) => Stop::Exit(status), Err(error) => Stop::Error(ProcessErrorStage::Wait, error) },
            read = stdout.read(&mut out_buf), if !output.stdout.eof => match read {
                Ok(0) => output.stdout.eof = true,
                Ok(n) => output.stdout.push(&out_buf[..n], spec.limits.output_bytes),
                Err(error) => break Stop::Error(ProcessErrorStage::ReadStdout, error),
            },
            read = stderr.read(&mut err_buf), if !output.stderr.eof => match read {
                Ok(0) => output.stderr.eof = true,
                Ok(n) => output.stderr.push(&err_buf[..n], spec.limits.output_bytes),
                Err(error) => break Stop::Error(ProcessErrorStage::ReadStderr, error),
            },
        }
    };
    if !matches!(stop, Stop::Exit(_)) {
        if let Err((stage, error)) = kill_and_reap(&mut child, spec.own_process_group).await {
            return failure(stage, error, output);
        }
    }
    let drain_deadline = Instant::now() + spec.limits.drain_timeout;
    while !output.stdout.eof || !output.stderr.eof {
        tokio::select! {
            biased;
            _ = sleep_until(drain_deadline) => break,
            read = stdout.read(&mut out_buf), if !output.stdout.eof => match read {
                Ok(0) => output.stdout.eof = true,
                Ok(n) => output.stdout.push(&out_buf[..n], spec.limits.output_bytes),
                Err(error) => return failure(ProcessErrorStage::ReadStdout, error, output),
            },
            read = stderr.read(&mut err_buf), if !output.stderr.eof => match read {
                Ok(0) => output.stderr.eof = true,
                Ok(n) => output.stderr.push(&err_buf[..n], spec.limits.output_bytes),
                Err(error) => return failure(ProcessErrorStage::ReadStderr, error, output),
            },
        }
    }
    match stop {
        Stop::Exit(status) => ProcessOutcome::Exited { status, output },
        Stop::Timeout => ProcessOutcome::TimedOut { output },
        Stop::Cancel => ProcessOutcome::Cancelled { output },
        Stop::Error(stage, error) => failure(stage, error, output),
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    fn fixture(script: &str, timeout: Duration, cap: usize) -> ProcessSpec {
        ProcessSpec::new(
            "/bin/sh",
            ProcessLimits::new(timeout, Duration::from_millis(50), cap).unwrap(),
        )
        .unwrap()
        .arg("-c")
        .arg(script)
    }

    #[tokio::test]
    async fn byte_output_nonzero_and_signal_are_not_transport_errors() {
        let result = spawn(fixture(
            "printf '\\377\\000'; printf err >&2; exit 7",
            Duration::from_secs(2),
            32,
        ))
        .wait()
        .await;
        match result {
            ProcessOutcome::Exited { status, output } => {
                assert_eq!(status.code(), Some(7));
                assert_eq!(output.stdout().bytes(), &[255, 0]);
                assert_eq!(output.stderr().bytes(), b"err");
                assert!(output.stdout().eof());
            }
            other => panic!("unexpected {other:?}"),
        }
        use std::os::unix::process::ExitStatusExt;
        match spawn(fixture("kill -TERM $$", Duration::from_secs(2), 32))
            .wait()
            .await
        {
            ProcessOutcome::Exited { status, .. } => assert_eq!(status.signal(), Some(15)),
            other => panic!("unexpected {other:?}"),
        }
    }

    #[tokio::test]
    async fn both_pipes_are_drained_and_capture_is_bounded() {
        let result = spawn(fixture("i=0; while [ $i -lt 20000 ]; do printf 12345678; printf abcdefgh >&2; i=$((i+1)); done", Duration::from_secs(10), 37)).wait().await;
        match result {
            ProcessOutcome::Exited { status, output } => {
                assert!(status.success());
                for stream in [output.stdout(), output.stderr()] {
                    assert_eq!(stream.bytes().len(), 37);
                    assert!(stream.truncated());
                    assert!(stream.eof());
                }
            }
            other => panic!("unexpected {other:?}"),
        }
    }

    #[tokio::test]
    async fn timeout_kills_and_reaps_direct_child() {
        let result = spawn(fixture(
            "printf '%s\\n' $$; while :; do :; done",
            Duration::from_millis(100),
            64,
        ))
        .wait()
        .await;
        match result {
            ProcessOutcome::TimedOut { output } => assert_reaped(&output),
            other => panic!("unexpected {other:?}"),
        }
    }
    fn assert_reaped(output: &CapturedOutput) {
        let pid = std::str::from_utf8(output.stdout().bytes()).unwrap().trim();
        assert!(!pid.is_empty());
        #[cfg(target_os = "linux")]
        assert!(
            !std::path::Path::new(&format!("/proc/{pid}")).exists(),
            "child still present (including zombie)"
        );
    }

    #[tokio::test]
    async fn explicit_cancellation_is_acknowledged_after_reap() {
        let mut handle = spawn(fixture(
            "printf '%s\\n' $$; while :; do :; done",
            Duration::from_secs(10),
            64,
        ));
        tokio::time::sleep(Duration::from_millis(100)).await;
        handle.cancel();
        match handle.wait().await {
            ProcessOutcome::Cancelled { output } => assert_reaped(&output),
            other => panic!("unexpected {other:?}"),
        }
    }

    #[tokio::test]
    async fn dropped_handle_keeps_supervisor_alive_to_reap() {
        let mut handle = spawn(fixture(
            "printf '%s\\n' $$; while :; do :; done",
            Duration::from_secs(10),
            64,
        ));
        tokio::time::sleep(Duration::from_millis(100)).await;
        // Observe the private supervisor directly: production Drop detaches it,
        // never aborts it. Dropping the owner must still trigger cancellation.
        let supervisor = handle.task.take().unwrap();
        drop(handle);
        match supervisor.await.unwrap() {
            ProcessOutcome::Cancelled { output } => assert_reaped(&output),
            other => panic!("unexpected {other:?}"),
        }
    }

    #[tokio::test]
    async fn cancellation_before_supervisor_poll_does_not_spawn() {
        let mut handle = spawn(fixture("exit 99", Duration::from_secs(1), 64));
        handle.cancel();
        assert!(matches!(
            handle.wait().await,
            ProcessOutcome::Cancelled { .. }
        ));
    }

    #[tokio::test]
    async fn spawn_error_and_invalid_limits_are_explicit() {
        let limits =
            ProcessLimits::new(Duration::from_secs(1), Duration::from_millis(20), 64).unwrap();
        let result =
            spawn(ProcessSpec::new("/nlspec-nonexistent-fixture/program", limits).unwrap())
                .wait()
                .await;
        assert!(
            matches!(result, ProcessOutcome::Error(error) if error.stage() == ProcessErrorStage::Spawn)
        );
        assert!(ProcessLimits::new(Duration::ZERO, Duration::from_secs(1), 1).is_err());
        assert!(ProcessLimits::new(Duration::from_secs(1), Duration::from_secs(1), 0).is_err());
        assert!(ProcessSpec::new("", limits).is_err());
    }
}
