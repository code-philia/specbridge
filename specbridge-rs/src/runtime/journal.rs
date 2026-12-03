//! Versioned, identity-bound, append-only JSONL. This is not a global request gate.
//! A failed/cancelled append poisons the writer: reopen/reload is deliberately not
//! an append API. Incomplete tails must be investigated rather than discarded.

use crate::runtime::budget::{
    AttemptId, BudgetOrigin, LaunchReceipt, Receipt, RequestBudget, Settlement,
};
use serde::{Deserialize, Serialize};
use std::{collections::HashSet, io, path::Path};
use tokio::{
    fs::{File, OpenOptions},
    io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader},
};

/// Version 1 lacked live budget provenance and is deliberately rejected.
pub const JOURNAL_VERSION: u32 = 2;
pub const MAX_RECORD_BYTES: usize = 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "IdentityWire")]
pub struct RunIdentity {
    run: String,
    source: String,
    config: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IdentityWire {
    run: String,
    source: String,
    config: String,
}
impl TryFrom<IdentityWire> for RunIdentity {
    type Error = &'static str;
    fn try_from(value: IdentityWire) -> Result<Self, Self::Error> {
        Self::new(value.run, value.source, value.config)
    }
}
impl RunIdentity {
    /// Source/config must be canonical identifiers supplied by the caller; this
    /// type validates representation, not the authenticity of a source digest.
    pub fn new(
        run: impl Into<String>,
        source: impl Into<String>,
        config: impl Into<String>,
    ) -> Result<Self, &'static str> {
        let value = Self {
            run: run.into(),
            source: source.into(),
            config: config.into(),
        };
        for part in [&value.run, &value.source, &value.config] {
            if part.is_empty()
                || part.len() > 256
                || part.trim() != part
                || part.chars().any(char::is_control)
            {
                return Err(
                    "identity components must be 1..=256 bytes, trimmed, without control characters",
                );
            }
        }
        Ok(value)
    }
    pub fn run(&self) -> &str {
        &self.run
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn config(&self) -> &str {
        &self.config
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "u32", into = "u32")]
struct Version(u32);
impl TryFrom<u32> for Version {
    type Error = &'static str;
    fn try_from(value: u32) -> Result<Self, Self::Error> {
        if value == JOURNAL_VERSION {
            Ok(Self(value))
        } else {
            Err("unsupported journal version")
        }
    }
}
impl From<Version> for u32 {
    fn from(value: Version) -> Self {
        value.0
    }
}

/// Live append input. Deserialized replay data cannot construct credentials.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JournalEvent {
    AttemptLaunched(LaunchReceipt),
    AttemptSettled(Receipt),
}
impl JournalEvent {
    fn origin(&self) -> &BudgetOrigin {
        match self {
            Self::AttemptLaunched(receipt) => receipt.origin(),
            Self::AttemptSettled(receipt) => receipt.origin(),
        }
    }
    fn replay(&self) -> ReplayEvent {
        match self {
            Self::AttemptLaunched(receipt) => ReplayEvent::AttemptLaunched(receipt.attempt()),
            Self::AttemptSettled(receipt) => ReplayEvent::AttemptSettled(SettlementRecord {
                attempt: receipt.attempt(),
                settlement: receipt.settlement(),
            }),
        }
    }
}

/// Wire observation only. It is not authenticated live settlement evidence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SettlementRecord {
    attempt: AttemptId,
    settlement: Settlement,
}
impl SettlementRecord {
    pub fn attempt(self) -> AttemptId {
        self.attempt
    }
    pub fn settlement(self) -> Settlement {
        self.settlement
    }
}

/// Serializable history, intentionally unusable as live append input.
///
/// ```compile_fail
/// use crate::runtime::journal::{Journal, ReplayEvent};
/// async fn forge(journal: &mut Journal, json: &str) {
///     let event: ReplayEvent = serde_json::from_str(json).unwrap();
///     journal.append(event).await.unwrap();
/// }
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "data",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum ReplayEvent {
    AttemptLaunched(AttemptId),
    AttemptSettled(SettlementRecord),
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "record", rename_all = "snake_case", deny_unknown_fields)]
enum Record {
    Header {
        version: Version,
        identity: RunIdentity,
    },
    Event {
        version: Version,
        identity: RunIdentity,
        sequence: u64,
        event: ReplayEvent,
    },
}

#[derive(Debug)]
pub enum JournalError {
    Io(io::Error),
    Json {
        line: u64,
        source: serde_json::Error,
    },
    Invalid {
        line: u64,
        reason: &'static str,
    },
    IdentityMismatch {
        line: u64,
    },
    BudgetOriginMismatch,
    Poisoned,
}
impl std::fmt::Display for JournalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(error) => write!(f, "journal I/O: {error}"),
            Self::Json { line, source } => write!(f, "journal JSON at line {line}: {source}"),
            Self::Invalid { line, reason } => write!(f, "invalid journal at line {line}: {reason}"),
            Self::IdentityMismatch { line } => {
                write!(f, "journal identity mismatch at line {line}")
            }
            Self::BudgetOriginMismatch => f.write_str("journal budget origin mismatch"),
            Self::Poisoned => f.write_str("journal writer poisoned by incomplete append"),
        }
    }
}
impl std::error::Error for JournalError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(error) => Some(error),
            Self::Json { source, .. } => Some(source),
            _ => None,
        }
    }
}
impl From<io::Error> for JournalError {
    fn from(value: io::Error) -> Self {
        Self::Io(value)
    }
}

#[derive(Default)]
struct History {
    launched: HashSet<AttemptId>,
    settled: HashSet<AttemptId>,
}
impl History {
    fn validate(&self, event: ReplayEvent, line: u64) -> Result<(), JournalError> {
        let reason = match event {
            ReplayEvent::AttemptLaunched(id) if id.get() != self.launched.len() as u64 + 1 => {
                Some("attempt ids must be contiguous and unique")
            }
            ReplayEvent::AttemptSettled(receipt) if !self.launched.contains(&receipt.attempt()) => {
                Some("settlement before launch")
            }
            ReplayEvent::AttemptSettled(receipt) if self.settled.contains(&receipt.attempt()) => {
                Some("duplicate settlement")
            }
            _ => None,
        };
        if let Some(reason) = reason {
            Err(JournalError::Invalid { line, reason })
        } else {
            Ok(())
        }
    }
    fn insert(&mut self, event: ReplayEvent) {
        match event {
            ReplayEvent::AttemptLaunched(id) => {
                self.launched.insert(id);
            }
            ReplayEvent::AttemptSettled(receipt) => {
                self.settled.insert(receipt.attempt());
            }
        }
    }
}

/// Exclusive file owner. No API opens an existing file for mutation.
pub struct Journal {
    origin: BudgetOrigin,
    file: File,
    identity: RunIdentity,
    next_sequence: u64,
    history: History,
    poisoned: bool,
}
impl Journal {
    /// Uses create_new, never truncation. Header is flushed and sync_all'd before
    /// return. Parent-directory fsync/power-loss persistence of the directory entry
    /// is platform-specific and not promised here. No implicit parent creation.
    pub async fn create(
        path: impl AsRef<Path>,
        identity: RunIdentity,
        budget: &RequestBudget,
    ) -> Result<Self, JournalError> {
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .await?;
        let mut journal = Self {
            origin: budget.origin(),
            file,
            identity,
            next_sequence: 1,
            history: History::default(),
            poisoned: true,
        };
        let record = Record::Header {
            version: Version(JOURNAL_VERSION),
            identity: journal.identity.clone(),
        };
        let encoded = encode(&record, 1)?;
        journal.persist(&encoded).await?;
        journal.poisoned = false;
        Ok(journal)
    }
    pub fn identity(&self) -> &RunIdentity {
        &self.identity
    }
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }
    /// Cancellation during this future leaves the writer poisoned even when the
    /// OS happened to persist the entire line. A successful return means sync_all
    /// completed. Budget and journal transitions are NOT an atomic transaction.
    pub async fn append(&mut self, event: JournalEvent) -> Result<(), JournalError> {
        if self.poisoned {
            return Err(JournalError::Poisoned);
        }
        if event.origin() != &self.origin {
            return Err(JournalError::BudgetOriginMismatch);
        }
        let event = event.replay();
        let line = self
            .next_sequence
            .checked_add(1)
            .ok_or(JournalError::Invalid {
                line: u64::MAX,
                reason: "sequence exhausted",
            })?;
        self.history.validate(event, line)?;
        let record = Record::Event {
            version: Version(JOURNAL_VERSION),
            identity: self.identity.clone(),
            sequence: self.next_sequence,
            event,
        };
        let encoded = encode(&record, line)?;
        self.poisoned = true;
        self.persist(&encoded).await?;
        self.history.insert(event);
        self.next_sequence += 1;
        self.poisoned = false;
        Ok(())
    }
    async fn persist(&mut self, encoded: &[u8]) -> Result<(), JournalError> {
        self.file.write_all(encoded).await?;
        self.file.flush().await?;
        self.file.sync_all().await?;
        Ok(())
    }
}
fn encode(record: &Record, line: u64) -> Result<Vec<u8>, JournalError> {
    let mut encoded =
        serde_json::to_vec(record).map_err(|source| JournalError::Json { line, source })?;
    encoded.push(b'\n');
    if encoded.len() > MAX_RECORD_BYTES {
        return Err(JournalError::Invalid {
            line,
            reason: "record exceeds byte limit",
        });
    }
    Ok(encoded)
}

/// Validated read-only replay. Unsettled attempts remain physical attempts with
/// unknown usage, not free capacity or known-zero tokens. No budget reset API.
#[derive(Debug)]
pub struct Replay {
    identity: RunIdentity,
    events: Vec<ReplayEvent>,
    unsettled: Vec<AttemptId>,
}
impl Replay {
    pub fn identity(&self) -> &RunIdentity {
        &self.identity
    }
    pub fn events(&self) -> &[ReplayEvent] {
        &self.events
    }
    pub fn unsettled(&self) -> &[AttemptId] {
        &self.unsettled
    }
}

pub async fn reload(
    path: impl AsRef<Path>,
    expected: &RunIdentity,
) -> Result<Replay, JournalError> {
    let mut reader = BufReader::new(File::open(path).await?);
    let mut line = 0u64;
    let mut events = Vec::new();
    let mut history = History::default();
    loop {
        let mut frame = Vec::new();
        let count = (&mut reader)
            .take((MAX_RECORD_BYTES + 1) as u64)
            .read_until(b'\n', &mut frame)
            .await?;
        if count == 0 {
            break;
        }
        line += 1;
        if count > MAX_RECORD_BYTES {
            return Err(JournalError::Invalid {
                line,
                reason: "record exceeds byte limit",
            });
        }
        if frame.last() != Some(&b'\n') {
            return Err(JournalError::Invalid {
                line,
                reason: "truncated tail (missing newline)",
            });
        }
        let record: Record =
            serde_json::from_slice(&frame).map_err(|source| JournalError::Json { line, source })?;
        match record {
            Record::Header { identity, .. } if line == 1 => {
                if &identity != expected {
                    return Err(JournalError::IdentityMismatch { line });
                }
            }
            Record::Event {
                identity,
                sequence,
                event,
                ..
            } if line > 1 => {
                if &identity != expected {
                    return Err(JournalError::IdentityMismatch { line });
                }
                if sequence != line - 1 {
                    return Err(JournalError::Invalid {
                        line,
                        reason: "noncontiguous sequence",
                    });
                }
                history.validate(event, line)?;
                history.insert(event);
                events.push(event);
            }
            _ => {
                return Err(JournalError::Invalid {
                    line,
                    reason: "expected one initial header followed by events",
                });
            }
        }
    }
    if line == 0 {
        return Err(JournalError::Invalid {
            line: 1,
            reason: "empty journal has no identity header",
        });
    }
    let mut unsettled: Vec<_> = history
        .launched
        .difference(&history.settled)
        .copied()
        .collect();
    unsettled.sort_by_key(|id| id.get());
    Ok(Replay {
        identity: expected.clone(),
        events,
        unsettled,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runtime::budget::{RequestBudget, RequestLimit, Settlement};
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);
    struct Temp(std::path::PathBuf);
    impl Temp {
        fn new() -> Self {
            Self(std::env::temp_dir().join(format!(
                "nlspec-runtime-{}-{}.jsonl",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            )))
        }
    }
    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    fn identity() -> RunIdentity {
        RunIdentity::new("run", "source", "config").unwrap()
    }

    #[tokio::test]
    async fn durable_roundtrip_and_create_new_no_overwrite() {
        let path = Temp::new();
        let id = identity();
        let budget = RequestBudget::new(RequestLimit::try_from(2).unwrap());
        let mut journal = Journal::create(&path.0, id.clone(), &budget).await.unwrap();
        assert!(Journal::create(&path.0, id.clone(), &budget).await.is_err());
        let first = budget.reserve().unwrap().launch();
        journal
            .append(JournalEvent::AttemptLaunched(first.launch_receipt()))
            .await
            .unwrap();
        journal
            .append(JournalEvent::AttemptSettled(
                first.settle(Settlement::Cancelled),
            ))
            .await
            .unwrap();
        let second = budget.reserve().unwrap().launch();
        journal
            .append(JournalEvent::AttemptLaunched(second.launch_receipt()))
            .await
            .unwrap();
        let replay = reload(&path.0, &id).await.unwrap();
        assert_eq!(replay.events().len(), 3);
        assert_eq!(replay.unsettled(), &[second.attempt()]);
        assert_eq!(replay.identity(), &id);
        assert!(matches!(
            reload(
                &path.0,
                &RunIdentity::new("other", "source", "config").unwrap()
            )
            .await,
            Err(JournalError::IdentityMismatch { .. })
        ));
    }

    #[tokio::test]
    async fn reject_empty_truncated_unknown_version_and_unknown_fields() {
        let path = Temp::new();
        let header = serde_json::to_string(&Record::Header {
            version: Version(JOURNAL_VERSION),
            identity: identity(),
        })
        .unwrap();
        for bytes in [
            Vec::new(),
            header.as_bytes().to_vec(),
            format!("{header}\n{{").into_bytes(),
            format!("{header}\n{{}}\n").into_bytes(),
            header
                .replace("\"version\":2", "\"version\":99")
                .into_bytes(),
            format!("{}\n", header.replace("\"version\":2", "\"version\":99")).into_bytes(),
            format!("{}\n", header.replacen('{', "{\"extra\":1,", 1)).into_bytes(),
            format!("{header}\n\n").into_bytes(),
            vec![b'x'; MAX_RECORD_BYTES + 1],
        ] {
            tokio::fs::write(&path.0, bytes).await.unwrap();
            assert!(reload(&path.0, &identity()).await.is_err());
        }
    }

    #[tokio::test]
    async fn event_identity_order_and_duplicate_settlement_are_checked() {
        let path = Temp::new();
        let budget = RequestBudget::new(RequestLimit::try_from(1).unwrap());
        let mut journal = Journal::create(&path.0, identity(), &budget).await.unwrap();
        let request = budget.reserve().unwrap().launch();
        let launch = request.launch_receipt();
        let receipt = request.settle(Settlement::Cancelled);
        assert!(
            journal
                .append(JournalEvent::AttemptSettled(receipt.clone()))
                .await
                .is_err()
        );
        journal
            .append(JournalEvent::AttemptLaunched(launch.clone()))
            .await
            .unwrap();
        assert!(
            journal
                .append(JournalEvent::AttemptLaunched(launch))
                .await
                .is_err()
        );
        journal
            .append(JournalEvent::AttemptSettled(receipt.clone()))
            .await
            .unwrap();
        assert!(
            journal
                .append(JournalEvent::AttemptSettled(receipt))
                .await
                .is_err()
        );
        drop(journal);
        let original = tokio::fs::read_to_string(&path.0).await.unwrap();
        for damaged in [
            original.replacen("\"sequence\":1", "\"sequence\":4", 1),
            original.replacen("\"run\":\"run\"", "\"run\":\"different\"", 2),
            format!("{original}{}\n", original.lines().last().unwrap()),
        ] {
            tokio::fs::write(&path.0, damaged).await.unwrap();
            assert!(reload(&path.0, &identity()).await.is_err());
        }
    }

    #[tokio::test]
    async fn cancelled_append_poison_is_sticky() {
        let path = Temp::new();
        let budget = RequestBudget::new(RequestLimit::try_from(1).unwrap());
        let mut journal = Journal::create(&path.0, identity(), &budget).await.unwrap();
        let request = budget.reserve().unwrap().launch();
        let event = JournalEvent::AttemptLaunched(request.launch_receipt());
        // Poll once to begin I/O, then drop the future before its first completion.
        let mut append = Box::pin(journal.append(event.clone()));
        std::future::poll_fn(|cx| {
            let _ = std::future::Future::poll(append.as_mut(), cx);
            std::task::Poll::Ready(())
        })
        .await;
        drop(append);
        assert!(journal.is_poisoned());
        assert!(matches!(
            journal.append(event).await,
            Err(JournalError::Poisoned)
        ));
    }

    #[tokio::test]
    async fn foreign_same_attempt_receipts_never_settle_local_work_or_change_journal() {
        let path = Temp::new();
        let local = RequestBudget::new(RequestLimit::try_from(1).unwrap());
        let foreign = RequestBudget::new(RequestLimit::try_from(1).unwrap());
        let mut journal = Journal::create(&path.0, identity(), &local).await.unwrap();
        let local_request = local.reserve().unwrap().launch();
        let foreign_request = foreign.reserve().unwrap().launch();
        assert_eq!(local_request.attempt(), foreign_request.attempt());
        let before = tokio::fs::read(&path.0).await.unwrap();
        assert!(matches!(
            journal
                .append(JournalEvent::AttemptLaunched(
                    foreign_request.launch_receipt()
                ))
                .await,
            Err(JournalError::BudgetOriginMismatch)
        ));
        assert_eq!(tokio::fs::read(&path.0).await.unwrap(), before);
        journal
            .append(JournalEvent::AttemptLaunched(
                local_request.launch_receipt(),
            ))
            .await
            .unwrap();
        let foreign_receipt = foreign_request.settle(Settlement::Completed(
            crate::runtime::budget::Usage::Unknown,
        ));
        assert!(matches!(
            journal
                .append(JournalEvent::AttemptSettled(foreign_receipt))
                .await,
            Err(JournalError::BudgetOriginMismatch)
        ));
        assert!(!journal.is_poisoned());
        let replay = reload(&path.0, &identity()).await.unwrap();
        assert_eq!(replay.unsettled(), &[local_request.attempt()]);
        assert_eq!(local.snapshot().settled(), 0);
        assert_eq!(foreign.snapshot().settled(), 1);
        journal
            .append(JournalEvent::AttemptSettled(
                local_request.settle(Settlement::Cancelled),
            ))
            .await
            .unwrap();
        assert!(
            reload(&path.0, &identity())
                .await
                .unwrap()
                .unsettled()
                .is_empty()
        );
    }

    #[tokio::test]
    async fn old_wire_version_and_forged_settlement_history_are_rejected() {
        let path = Temp::new();
        tokio::fs::write(&path.0,b"{\"record\":\"header\",\"version\":1,\"identity\":{\"run\":\"run\",\"source\":\"source\",\"config\":\"config\"}}\n").await.unwrap();
        assert!(reload(&path.0, &identity()).await.is_err());
        let header = serde_json::to_string(&Record::Header {
            version: Version(JOURNAL_VERSION),
            identity: identity(),
        })
        .unwrap();
        let event = serde_json::to_string(&Record::Event {
            version: Version(JOURNAL_VERSION),
            identity: identity(),
            sequence: 1,
            event: ReplayEvent::AttemptSettled(SettlementRecord {
                attempt: AttemptId::try_from(1).unwrap(),
                settlement: Settlement::Cancelled,
            }),
        })
        .unwrap();
        tokio::fs::write(&path.0, format!("{header}\n{event}\n"))
            .await
            .unwrap();
        assert!(reload(&path.0, &identity()).await.is_err());
    }

    #[test]
    fn identity_deserialization_is_validated() {
        assert!(
            serde_json::from_str::<RunIdentity>(r#"{"run":" ","source":"s","config":"c"}"#)
                .is_err()
        );
        assert!(
            serde_json::from_str::<RunIdentity>(
                r#"{"run":"r","source":"s","config":"c","extra":1}"#
            )
            .is_err()
        );
    }
}
