//! Local physical-attempt accounting, not a concurrency or machine-wide LLM gate.
//! Reservations may be released before launch; launched attempts never refund capacity.

use std::sync::{Arc, Mutex, MutexGuard};

use serde::{Deserialize, Serialize};

/// A positive physical-attempt limit. Live budgets cannot be deserialized/reset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "u64", into = "u64")]
pub struct RequestLimit(u64);

impl TryFrom<u64> for RequestLimit {
    type Error = &'static str;
    fn try_from(value: u64) -> Result<Self, Self::Error> {
        if value == 0 {
            Err("request limit must be positive")
        } else {
            Ok(Self(value))
        }
    }
}
impl From<RequestLimit> for u64 {
    fn from(value: RequestLimit) -> Self {
        value.0
    }
}

/// Monotonic physical-attempt identifier within one budget (never zero).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(try_from = "u64", into = "u64")]
pub struct AttemptId(u64);
impl AttemptId {
    pub fn get(self) -> u64 {
        self.0
    }
}
impl TryFrom<u64> for AttemptId {
    type Error = &'static str;
    fn try_from(value: u64) -> Result<Self, Self::Error> {
        if value == 0 {
            Err("attempt id must be positive")
        } else {
            Ok(Self(value))
        }
    }
}
impl From<AttemptId> for u64 {
    fn from(value: AttemptId) -> Self {
        value.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TokenUsage {
    input: u64,
    output: u64,
}
impl TokenUsage {
    pub fn new(input: u64, output: u64) -> Self {
        Self { input, output }
    }
    pub fn input(self) -> u64 {
        self.input
    }
    pub fn output(self) -> u64 {
        self.output
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "tokens",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum Usage {
    Known(TokenUsage),
    Unknown,
}

/// Cancelled/abandoned attempts cannot carry fabricated zero/known usage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "usage",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum Settlement {
    Completed(Usage),
    Failed(Usage),
    Cancelled,
    Abandoned,
}
impl Settlement {
    pub fn usage(self) -> Usage {
        match self {
            Self::Completed(usage) | Self::Failed(usage) => usage,
            Self::Cancelled | Self::Abandoned => Usage::Unknown,
        }
    }
}

/// Private allocation identity, retained by credentials so addresses cannot be reused.
#[derive(Debug, Clone)]
pub(crate) struct BudgetOrigin(Arc<()>);
impl PartialEq for BudgetOrigin {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for BudgetOrigin {}

/// Live launch evidence. Only a launched request can issue this credential.
/// It deliberately has no serialization or deserialization implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LaunchReceipt {
    origin: BudgetOrigin,
    attempt: AttemptId,
}
impl LaunchReceipt {
    pub fn attempt(&self) -> AttemptId {
        self.attempt
    }
    pub(crate) fn origin(&self) -> &BudgetOrigin {
        &self.origin
    }
}

/// Live settlement evidence; wire records cannot be promoted to this type.
///
/// ```compile_fail
/// use crate::runtime::budget::Receipt;
/// let forged: Receipt = serde_json::from_str(
///     r#"{"attempt":1,"settlement":{"kind":"completed","usage":{"kind":"unknown"}}}"#
/// ).unwrap();
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    origin: BudgetOrigin,
    attempt: AttemptId,
    settlement: Settlement,
}
impl Receipt {
    pub fn attempt(&self) -> AttemptId {
        self.attempt
    }
    pub fn settlement(&self) -> Settlement {
        self.settlement
    }
    pub(crate) fn origin(&self) -> &BudgetOrigin {
        &self.origin
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BudgetExhausted;
impl std::fmt::Display for BudgetExhausted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("physical request budget exhausted")
    }
}
impl std::error::Error for BudgetExhausted {}

#[derive(Debug, Default)]
struct State {
    reserved: u64,
    launched: u64,
    settled: u64,
    unknown: u64,
    input: u128,
    output: u128,
}
struct Inner {
    origin: BudgetOrigin,
    limit: RequestLimit,
    state: Mutex<State>,
}
impl Inner {
    fn lock(&self) -> MutexGuard<'_, State> {
        // No user callbacks execute under this lock; preserve accounting on poison.
        self.state.lock().unwrap_or_else(|error| error.into_inner())
    }
    fn settle(&self, attempt: AttemptId, settlement: Settlement) -> Receipt {
        let mut state = self.lock();
        state.settled += 1;
        match settlement.usage() {
            Usage::Known(tokens) => {
                state.input += u128::from(tokens.input);
                state.output += u128::from(tokens.output);
            }
            Usage::Unknown => state.unknown += 1,
        }
        Receipt {
            origin: self.origin.clone(),
            attempt,
            settlement,
        }
    }
}

/// Shared local budget. Every retry must acquire and launch a new reservation.
/// Call `launch` immediately before dispatching a physical attempt, without an await
/// between the transition and dispatch. No network request is made by this type.
#[derive(Clone)]
pub struct RequestBudget {
    inner: Arc<Inner>,
}
impl RequestBudget {
    pub fn new(limit: RequestLimit) -> Self {
        Self {
            inner: Arc::new(Inner {
                origin: BudgetOrigin(Arc::new(())),
                limit,
                state: Mutex::new(State::default()),
            }),
        }
    }
    pub(crate) fn origin(&self) -> BudgetOrigin {
        self.inner.origin.clone()
    }
    pub fn reserve(&self) -> Result<ReservedRequest, BudgetExhausted> {
        let mut state = self.inner.lock();
        if state.reserved >= self.inner.limit.0 - state.launched {
            return Err(BudgetExhausted);
        }
        state.reserved += 1;
        Ok(ReservedRequest {
            inner: Some(self.inner.clone()),
        })
    }
    pub fn snapshot(&self) -> BudgetSnapshot {
        let state = self.inner.lock();
        BudgetSnapshot {
            limit: self.inner.limit.0,
            reserved: state.reserved,
            launched: state.launched,
            settled: state.settled,
            unknown: state.unknown,
            input: state.input,
            output: state.output,
        }
    }
}

/// Immutable observation only, intentionally not a deserializable live budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BudgetSnapshot {
    limit: u64,
    reserved: u64,
    launched: u64,
    settled: u64,
    unknown: u64,
    input: u128,
    output: u128,
}
impl BudgetSnapshot {
    pub fn limit(self) -> u64 {
        self.limit
    }
    pub fn reserved(self) -> u64 {
        self.reserved
    }
    pub fn launched(self) -> u64 {
        self.launched
    }
    pub fn settled(self) -> u64 {
        self.settled
    }
    pub fn in_flight(self) -> u64 {
        self.launched - self.settled
    }
    pub fn unknown_usage(self) -> u64 {
        self.unknown
    }
    /// Known subtotal only, not total usage while unknown/in-flight attempts exist.
    pub fn known_tokens(self) -> (u128, u128) {
        (self.input, self.output)
    }
    pub fn remaining(self) -> u64 {
        self.limit - self.launched - self.reserved
    }
}

/// Dropping an unlaunched reservation releases only that reservation.
///
/// ```compile_fail
/// use crate::runtime::budget::{RequestBudget, RequestLimit, Settlement};
/// let budget = RequestBudget::new(RequestLimit::try_from(1).unwrap());
/// let reserved = budget.reserve().unwrap();
/// reserved.settle(Settlement::Cancelled); // must launch first
/// ```
#[must_use]
pub struct ReservedRequest {
    inner: Option<Arc<Inner>>,
}
impl ReservedRequest {
    pub fn launch(mut self) -> LaunchedRequest {
        let inner = self.inner.take().expect("reservation owns budget");
        let attempt = {
            let mut state = inner.lock();
            state.reserved -= 1;
            state.launched += 1;
            AttemptId(state.launched)
        };
        LaunchedRequest {
            inner: Some(inner),
            attempt,
        }
    }
}
impl Drop for ReservedRequest {
    fn drop(&mut self) {
        if let Some(inner) = self.inner.take() {
            inner.lock().reserved -= 1;
        }
    }
}

/// Consumed by settlement; drop (including async cancellation) settles unknown.
#[must_use]
pub struct LaunchedRequest {
    inner: Option<Arc<Inner>>,
    attempt: AttemptId,
}
impl LaunchedRequest {
    pub fn launch_receipt(&self) -> LaunchReceipt {
        LaunchReceipt {
            origin: self
                .inner
                .as_ref()
                .expect("launched request owns budget")
                .origin
                .clone(),
            attempt: self.attempt,
        }
    }
    pub fn attempt(&self) -> AttemptId {
        self.attempt
    }
    pub fn settle(mut self, settlement: Settlement) -> Receipt {
        self.inner
            .take()
            .expect("launched request owns budget")
            .settle(self.attempt, settlement)
    }
}
impl Drop for LaunchedRequest {
    fn drop(&mut self) {
        if let Some(inner) = self.inner.take() {
            inner.settle(self.attempt, Settlement::Abandoned);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn reservations_release_but_physical_retries_never_refund() {
        let budget = RequestBudget::new(RequestLimit::try_from(2).unwrap());
        let reservation = budget.reserve().unwrap();
        assert_eq!(budget.snapshot().reserved(), 1);
        drop(reservation);
        let first = budget.reserve().unwrap().launch();
        assert_eq!(first.attempt().get(), 1);
        first.settle(Settlement::Failed(Usage::Known(TokenUsage::new(3, 4))));
        budget
            .reserve()
            .unwrap()
            .launch()
            .settle(Settlement::Cancelled);
        assert!(budget.reserve().is_err());
        let snapshot = budget.snapshot();
        assert_eq!(snapshot.launched(), 2);
        assert_eq!(snapshot.settled(), 2);
        assert_eq!(snapshot.unknown_usage(), 1);
        assert_eq!(snapshot.known_tokens(), (3, 4));
    }

    #[tokio::test]
    async fn task_abort_settles_unknown_and_does_not_revive_budget() {
        let budget = RequestBudget::new(RequestLimit::try_from(1).unwrap());
        let request = budget.reserve().unwrap().launch();
        let (ready, started) = tokio::sync::oneshot::channel();
        let task = tokio::spawn(async move {
            let _request = request;
            ready.send(()).unwrap();
            std::future::pending::<()>().await;
        });
        started.await.unwrap();
        task.abort();
        assert!(task.await.unwrap_err().is_cancelled());
        assert_eq!(budget.snapshot().unknown_usage(), 1);
        assert_eq!(budget.snapshot().in_flight(), 0);
        assert!(budget.reserve().is_err());
    }

    #[tokio::test]
    async fn concurrent_reservations_obey_shared_local_limit() {
        let budget = RequestBudget::new(RequestLimit::try_from(7).unwrap());
        let mut tasks = Vec::new();
        for _ in 0..40 {
            let budget = budget.clone();
            tasks.push(tokio::spawn(async move {
                if let Ok(reserved) = budget.reserve() {
                    reserved
                        .launch()
                        .settle(Settlement::Completed(Usage::Unknown));
                    true
                } else {
                    false
                }
            }));
        }
        let mut count = 0;
        for task in tasks {
            if task.await.unwrap() {
                count += 1;
            }
        }
        assert_eq!(count, 7);
        assert_eq!(budget.snapshot().unknown_usage(), 7);
    }

    #[test]
    fn deserialize_rejects_invalid_states() {
        assert!(serde_json::from_str::<RequestLimit>("0").is_err());
        assert!(serde_json::from_str::<AttemptId>("0").is_err());
        assert!(
            serde_json::from_str::<Settlement>(
                r#"{"kind":"cancelled","usage":{"kind":"known","tokens":{"input":0,"output":0}}}"#
            )
            .is_err()
        );
        assert!(serde_json::from_str::<TokenUsage>(r#"{"input":0,"output":0,"extra":1}"#).is_err());
    }
}
