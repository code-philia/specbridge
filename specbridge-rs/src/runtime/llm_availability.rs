//! Experiment-wide upstream backpressure. This never edits or resets circuit state.
use super::*;
use rustix::fs::{FlockOperation, flock};
use serde::Deserialize;
use std::fs::{File, OpenOptions};

#[derive(Clone)]
pub(super) struct Availability {
    directory: PathBuf,
    pub(super) pause: Duration,
    pub(super) recovery: Duration,
    pub(super) spacing: Duration,
    pub(super) rate_limit_pause: Duration,
}
#[derive(Default, Serialize, Deserialize)]
struct State {
    next_ms: u128,
    recovery_until_ms: u128,
    spacing_ms: u128,
}
impl Availability {
    pub(super) fn new(circuit: &Circuit) -> Self {
        Self {
            directory: circuit.path().parent().expect("circuit parent").to_owned(),
            pause: Duration::from_secs(5),
            recovery: Duration::from_secs(30),
            spacing: Duration::from_secs(1),
            rate_limit_pause: Duration::from_secs(60),
        }
    }
    // No in-memory cache: independent clients/processes observe the same state.
    // The kernel lock covers only a short state transaction, never an async wait.
    async fn transaction(
        &self,
        pause: Option<Duration>,
        claim: bool,
        refusal: bool,
    ) -> Result<Duration> {
        let this = self.clone();
        tokio::task::spawn_blocking(move || {
            let lock = OpenOptions::new()
                .create(true)
                .truncate(false)
                .read(true)
                .write(true)
                .open(this.directory.join("api-availability.lock"))?;
            flock(&lock, FlockOperation::LockExclusive)?;
            let path = this.directory.join("api-availability.json");
            let mut state: State = match File::open(&path) {
                Ok(file) => serde_json::from_reader(file)?,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => State::default(),
                Err(error) => return Err(error.into()),
            };
            let now = now_ms();
            if let Some(pause) = pause.filter(|_| !refusal || now >= state.recovery_until_ms) {
                state.next_ms = state.next_ms.max(now + pause.as_millis());
                state.recovery_until_ms = state
                    .recovery_until_ms
                    .max(state.next_ms + this.recovery.as_millis());
                state.spacing_ms = this.spacing.as_millis();
                atomic_json(&path, &state)?;
            }
            let remaining = state.next_ms.saturating_sub(now);
            let wait = if claim && remaining == 0 && now < state.recovery_until_ms {
                state.next_ms = now + state.spacing_ms;
                atomic_json(&path, &state)?;
                0
            } else {
                remaining
            };
            Ok(Duration::from_millis(wait.min(u64::MAX as u128) as u64))
        })
        .await?
    }
    pub(super) async fn publish(&self) -> Result<()> {
        self.transaction(Some(self.pause), false, false).await?;
        Ok(())
    }
    // A 403 starts one bounded recovery window. Repeated refusals inside that
    // window remain ordinary failed calls and cannot renew shared backpressure.
    pub(super) async fn publish_refusal(&self) -> Result<()> {
        self.transaction(Some(self.pause), false, true).await?;
        Ok(())
    }
    pub(super) async fn publish_rate_limit(&self, retry_after: Option<Duration>) -> Result<()> {
        let pause = retry_after.unwrap_or_default().max(self.rate_limit_pause);
        self.transaction(Some(pause), false, false).await?;
        Ok(())
    }
    pub(super) async fn remaining(&self, claim: bool) -> Result<Duration> {
        self.transaction(None, claim, false).await
    }
    pub(super) async fn wait(&self, circuit: &Circuit, delay: Duration) -> Result<()> {
        tokio::select! { biased;
            error = circuit.wait_open() => Err(error),
            _ = tokio::time::sleep(delay.min(Duration::from_millis(25))) => Ok(())
        }
    }
}
