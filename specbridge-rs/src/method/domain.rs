//! Backend-driven, autoregressive four-stage protocol (not semantic verification).
//!
//! Generation only receives [`PublicContext`]. Reference-assisted judgment and learning
//! are separate capabilities; do not use their artifacts to train held-out evaluation.
//! External adapters are trusted to call an LLM and to acknowledge only durable writes.
//! There is intentionally no AST/string comparator, network client, or fixture backend.
//!
//! Stages cannot be skipped:
//! ```compile_fail
//! use crate::method::domain::{Pipeline, InputType, Postcondition, GenerationBackend};
//! fn skip(p: Pipeline<InputType>) -> Pipeline<Postcondition> { p }
//! ```
//! A confirmed mismatch cannot complete before learning:
//! ```compile_fail
//! use crate::method::domain::{Pipeline, AwaitingLearning, Postcondition};
//! fn skip(p: Pipeline<AwaitingLearning<Postcondition>>) { p.finish(); }
//! ```
//! Nor can a receipt be supplied or forged to bypass persistence:
//! ```compile_fail
//! use crate::method::domain::{Pipeline, AwaitingLearning, Postcondition, LearningReceipt};
//! fn skip(p: Pipeline<AwaitingLearning<Postcondition>>, r: LearningReceipt) {
//!     p.advance(r);
//! }
//! ```
//! Generated stages cannot generate the next stage before judgment:
//! ```compile_fail
//! use crate::method::domain::{Pipeline, Generated, InputType, GenerationBackend};
//! async fn skip(p: Pipeline<Generated<InputType>>, b: &impl GenerationBackend) {
//!     p.generate(b).await;
//! }
//! ```
//! Output fields and state deserializers cannot bypass invariants:
//! ```compile_fail
//! use crate::method::domain::InputTypeOutput;
//! let invalid = InputTypeOutput(String::new());
//! ```
//! ```compile_fail
//! use crate::method::domain::{Pipeline, Complete};
//! let forged: Pipeline<Complete> = serde_json::from_str("{}").unwrap();
//! ```
//! ```compile_fail
//! use crate::method::domain::LearningReceipt;
//! let forged: LearningReceipt = serde_json::from_str("{}").unwrap();
//! ```
//! Private reference data has no serialization or debug implementation:
//! ```compile_fail
//! use crate::method::domain::PrivateReference;
//! fn log(reference: PrivateReference) { println!("{reference:?}"); }
//! ```
//! ```compile_fail
//! use crate::method::domain::PrivateReference;
//! fn encode(reference: PrivateReference) { serde_json::to_string(&reference).unwrap(); }
//! ```

use std::future::Future;

use anyhow::{Result, bail};
use serde::{Deserialize, Deserializer, Serialize};

/// Nonempty Unicode-trimmed text; no public field or unchecked deserializer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct NonEmpty(String);

impl NonEmpty {
    pub fn new(value: impl Into<String>) -> Result<Self> {
        let value = value.into();
        if value.trim().is_empty() {
            bail!("text must not be empty or whitespace");
        }
        Ok(Self(value))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for NonEmpty {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        Self::new(String::deserialize(deserializer)?).map_err(serde::de::Error::custom)
    }
}

macro_rules! output {
    ($name:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(transparent)]
        pub struct $name(NonEmpty);

        impl $name {
            pub fn new(value: impl Into<String>) -> Result<Self> {
                NonEmpty::new(value).map(Self)
            }

            pub fn as_str(&self) -> &str {
                self.0.as_str()
            }
        }
    };
}

output!(InputTypeOutput);
output!(OutputTypeOutput);
output!(PreconditionOutput);
output!(PostconditionOutput);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StageName {
    InputType,
    OutputType,
    Precondition,
    Postcondition,
}

/// Only explicitly public NL, signature, and allowed supporting definitions.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicTask {
    id: NonEmpty,
    natural_language: NonEmpty,
    signature: NonEmpty,
    supporting_definitions: Vec<NonEmpty>,
}

impl PublicTask {
    pub fn new(
        id: impl Into<String>,
        natural_language: impl Into<String>,
        signature: impl Into<String>,
        supporting_definitions: Vec<NonEmpty>,
    ) -> Result<Self> {
        Ok(Self {
            id: NonEmpty::new(id)?,
            natural_language: NonEmpty::new(natural_language)?,
            signature: NonEmpty::new(signature)?,
            supporting_definitions,
        })
    }

    pub fn id(&self) -> &str {
        self.id.as_str()
    }
    pub fn natural_language(&self) -> &str {
        self.natural_language.as_str()
    }
    pub fn signature(&self) -> &str {
        self.signature.as_str()
    }
    pub fn type_desc(&self) -> Result<crate::interop::TypeDesc> {
        crate::datasets::type_desc_from_signature(self.signature())
    }
    pub fn supporting_definitions(&self) -> &[NonEmpty] {
        &self.supporting_definitions
    }
}

/// Deliberately neither Debug nor Serialize/Deserialize. Only trusted judge/learner
/// adapters should use the explicit stage accessor. Never put this in generation input.
pub struct PrivateReference {
    input_type: InputTypeOutput,
    output_type: OutputTypeOutput,
    precondition: PreconditionOutput,
    postcondition: PostconditionOutput,
}

impl PrivateReference {
    pub fn new(
        input_type: InputTypeOutput,
        output_type: OutputTypeOutput,
        precondition: PreconditionOutput,
        postcondition: PostconditionOutput,
    ) -> Self {
        Self {
            input_type,
            output_type,
            precondition,
            postcondition,
        }
    }

    pub fn for_stage(&self, stage: StageName) -> &str {
        match stage {
            StageName::InputType => self.input_type.as_str(),
            StageName::OutputType => self.output_type.as_str(),
            StageName::Precondition => self.precondition.as_str(),
            StageName::Postcondition => self.postcondition.as_str(),
        }
    }
}

/// Read-only, generated-prefix context; no reference, judgments, or learned private text.
/// No Deserialize: callers cannot fabricate a completed prefix.
#[derive(Debug, Serialize)]
pub struct PublicContext {
    task: PublicTask,
    input_type: Option<InputTypeOutput>,
    output_type: Option<OutputTypeOutput>,
    precondition: Option<PreconditionOutput>,
    postcondition: Option<PostconditionOutput>,
}

impl PublicContext {
    pub fn task(&self) -> &PublicTask {
        &self.task
    }
    pub fn input_type(&self) -> Option<&InputTypeOutput> {
        self.input_type.as_ref()
    }
    pub fn output_type(&self) -> Option<&OutputTypeOutput> {
        self.output_type.as_ref()
    }
    pub fn precondition(&self) -> Option<&PreconditionOutput> {
        self.precondition.as_ref()
    }
    pub fn postcondition(&self) -> Option<&PostconditionOutput> {
        self.postcondition.as_ref()
    }
}

/// Implement with real generation calls. All four entrypoints are public-input-only.
/// RPIT futures are Send and support async implementations without async-trait.
/// These traits use static dispatch, not `dyn` dispatch.
pub trait GenerationBackend: Sync {
    fn input_type(
        &self,
        input: &PublicContext,
    ) -> impl Future<Output = Result<InputTypeOutput>> + Send;
    fn output_type(
        &self,
        input: &PublicContext,
    ) -> impl Future<Output = Result<OutputTypeOutput>> + Send;
    fn precondition(
        &self,
        input: &PublicContext,
    ) -> impl Future<Output = Result<PreconditionOutput>> + Send;
    fn postcondition(
        &self,
        input: &PublicContext,
    ) -> impl Future<Output = Result<PostconditionOutput>> + Send;
}

/// A model judgment is heuristic evidence, never a proof of equivalence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "result", rename_all = "snake_case", deny_unknown_fields)]
pub enum MismatchJudgment {
    Match { receipt: NonEmpty },
    ConfirmedMismatch { reason: NonEmpty, receipt: NonEmpty },
}

/// Private-capability request: intentionally no Debug/Serialize.
pub struct JudgmentRequest<'a> {
    context: &'a PublicContext,
    stage: StageName,
    generated: &'a str,
    reference: &'a str,
}

impl JudgmentRequest<'_> {
    pub fn context(&self) -> &PublicContext {
        self.context
    }
    pub fn stage(&self) -> StageName {
        self.stage
    }
    pub fn generated(&self) -> &str {
        self.generated
    }
    pub fn reference(&self) -> &str {
        self.reference
    }
}

/// Must call the configured external LLM (semantic AND required reference-form judgment).
/// Never implement production judgment with AST equality, string equality, or proofs.
/// Infrastructure failures/unknown responses must return Err, not Match.
pub trait LlmMismatchBackend: Sync {
    fn judge(
        &self,
        request: JudgmentRequest<'_>,
    ) -> impl Future<Output = Result<MismatchJudgment>> + Send;
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ArtifactKind {
    ScenarioSkill { scenario: NonEmpty },
    StageGuidance,
    DefaultGuidance,
}

/// A lesson to persist in an isolated training namespace, not a generation prompt.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LearningArtifact {
    kind: ArtifactKind,
    content: NonEmpty,
}

impl LearningArtifact {
    pub fn new(kind: ArtifactKind, content: impl Into<String>) -> Result<Self> {
        Ok(Self {
            kind,
            content: NonEmpty::new(content)?,
        })
    }
    pub fn kind(&self) -> &ArtifactKind {
        &self.kind
    }
    pub fn content(&self) -> &str {
        self.content.as_str()
    }
}

/// Private learning input, never forwarded to generation.
pub struct LearningRequest<'a> {
    judgment: JudgmentRequest<'a>,
    reason: &'a NonEmpty,
    judgment_receipt: &'a NonEmpty,
}

impl LearningRequest<'_> {
    pub fn judgment(&self) -> &JudgmentRequest<'_> {
        &self.judgment
    }
    pub fn reason(&self) -> &str {
        self.reason.as_str()
    }
    pub fn judgment_receipt(&self) -> &str {
        self.judgment_receipt.as_str()
    }
}

/// Return a scenario skill, stage/default guidance, or None when no skill is available.
/// None is NOT a skip: the protocol persists bounded stage guidance from the LLM reason.
/// Errors leave the exact mismatch awaiting learning.
pub trait LearningBackend: Sync {
    fn propose(
        &self,
        request: LearningRequest<'_>,
    ) -> impl Future<Output = Result<Option<LearningArtifact>>> + Send;
}

/// Durable storage acknowledgment. Only the storage adapter may attest durability.
/// This is not a learning receipt and cannot itself advance any pipeline.
#[derive(Clone, Debug)]
pub struct PersistenceAck {
    location: NonEmpty,
    version: NonEmpty,
}

impl PersistenceAck {
    pub fn new(location: impl Into<String>, version: impl Into<String>) -> Result<Self> {
        Ok(Self {
            location: NonEmpty::new(location)?,
            version: NonEmpty::new(version)?,
        })
    }
    pub fn location(&self) -> &str {
        self.location.as_str()
    }
    pub fn version(&self) -> &str {
        self.version.as_str()
    }
}

/// Binding for an artifact write. Persist all fields with the artifact.
/// Use the full binding for idempotent retries after cancellation/uncertain acknowledgment.
#[derive(Serialize)]
pub struct LearningWrite<'a> {
    task_id: &'a str,
    stage: StageName,
    generated: &'a str,
    reason: &'a NonEmpty,
    judgment_receipt: &'a NonEmpty,
    artifact: &'a LearningArtifact,
}

impl LearningWrite<'_> {
    pub fn task_id(&self) -> &str {
        self.task_id
    }
    pub fn stage(&self) -> StageName {
        self.stage
    }
    pub fn generated(&self) -> &str {
        self.generated
    }
    pub fn reason(&self) -> &str {
        self.reason.as_str()
    }
    pub fn judgment_receipt(&self) -> &str {
        self.judgment_receipt.as_str()
    }
    pub fn artifact(&self) -> &LearningArtifact {
        self.artifact
    }
}

/// Return Ok ONLY after the bound artifact has been durably persisted (not queued).
/// A lying adapter is outside this protocol's trust boundary. No adapter is supplied
/// here; implementations must provide their own isolation, atomicity and durability.
pub trait LearningStore: Sync {
    fn persist(
        &self,
        write: LearningWrite<'_>,
    ) -> impl Future<Output = Result<PersistenceAck>> + Send;
}

/// Minted only after LearningStore::persist succeeds for this particular mismatch.
/// No public constructor, fields, Clone or Deserialize.
pub struct LearningReceipt {
    stage: StageName,
    task_id: NonEmpty,
    generated: NonEmpty,
    judgment_receipt: NonEmpty,
    artifact: LearningArtifact,
    persistence: PersistenceAck,
}

impl LearningReceipt {
    pub fn stage(&self) -> StageName {
        self.stage
    }
    pub fn task_id(&self) -> &str {
        self.task_id.as_str()
    }
    pub fn generated(&self) -> &str {
        self.generated.as_str()
    }
    pub fn judgment_receipt(&self) -> &str {
        self.judgment_receipt.as_str()
    }
    pub fn artifact(&self) -> &LearningArtifact {
        &self.artifact
    }
    pub fn persistence(&self) -> &PersistenceAck {
        &self.persistence
    }
}

mod sealed {
    pub trait Sealed {}
}

pub struct InputType;
pub struct OutputType;
pub struct Precondition;
pub struct Postcondition;
pub struct Complete;

/// Sealed so downstream code cannot introduce a stage or change its successor.
pub trait Stage: sealed::Sealed + Send + Sync + Sized {
    type Output: AsRef<str> + Send + Sync;
    type Next;
    const NAME: StageName;
    #[doc(hidden)]
    fn next() -> Self::Next;
    fn generate<B: GenerationBackend>(
        backend: &B,
        context: &PublicContext,
    ) -> impl Future<Output = Result<Self::Output>> + Send;
    #[doc(hidden)]
    fn apply(context: &mut PublicContext, output: Self::Output);
}

macro_rules! stage {
    ($stage:ident, $output:ident, $next:ident, $field:ident, $name:ident) => {
        impl sealed::Sealed for $stage {}
        impl AsRef<str> for $output {
            fn as_ref(&self) -> &str {
                self.as_str()
            }
        }
        impl Stage for $stage {
            type Output = $output;
            type Next = $next;
            const NAME: StageName = StageName::$name;
            fn next() -> Self::Next {
                $next
            }
            fn generate<B: GenerationBackend>(
                backend: &B,
                context: &PublicContext,
            ) -> impl Future<Output = Result<Self::Output>> + Send {
                backend.$field(context)
            }
            fn apply(context: &mut PublicContext, output: Self::Output) {
                context.$field = Some(output);
            }
        }
    };
}
stage!(
    InputType,
    InputTypeOutput,
    OutputType,
    input_type,
    InputType
);
stage!(
    OutputType,
    OutputTypeOutput,
    Precondition,
    output_type,
    OutputType
);
stage!(
    Precondition,
    PreconditionOutput,
    Postcondition,
    precondition,
    Precondition
);
stage!(
    Postcondition,
    PostconditionOutput,
    Complete,
    postcondition,
    Postcondition
);

/// Pipeline state has no public construction or deserialization escape hatch.
/// It does not implement Debug/Serialize because it owns private references.
pub struct Pipeline<S> {
    context: Box<PublicContext>,
    reference: Box<PrivateReference>,
    records: Vec<StageRecord>,
    state: Box<S>,
}

pub struct Generated<S: Stage> {
    output: S::Output,
}
pub struct AwaitingLearning<S: Stage> {
    output: S::Output,
    reason: NonEmpty,
    judgment_receipt: NonEmpty,
    proposal: Option<LearningArtifact>,
    receipt: Option<LearningReceipt>,
}
pub struct Learned<S: Stage> {
    pending: Box<AwaitingLearning<S>>,
}

/// Successful judgment either advances or creates an obligatory learning state.
#[must_use]
pub enum Judged<S: Stage> {
    Match(Pipeline<S::Next>),
    AwaitingLearning(Pipeline<AwaitingLearning<S>>),
}

/// Operational failure with its original state, not a semantic negative judgment.
/// No Debug to prevent an arbitrary backend error from logging private context.
pub struct Failure<S> {
    error: anyhow::Error,
    pending: S,
}

impl<S> Failure<S> {
    /// Inspect explicitly; backend errors may themselves contain sensitive text.
    pub fn error(&self) -> &anyhow::Error {
        &self.error
    }
    pub fn into_pending(self) -> S {
        self.pending
    }
    pub fn into_parts(self) -> (anyhow::Error, S) {
        (self.error, self.pending)
    }
}

pub struct StageRecord {
    stage: StageName,
    judgment: MismatchJudgment,
    learning: Option<LearningReceipt>,
}

impl StageRecord {
    pub fn stage(&self) -> StageName {
        self.stage
    }
    pub fn judgment(&self) -> &MismatchJudgment {
        &self.judgment
    }
    pub fn learning(&self) -> Option<&LearningReceipt> {
        self.learning.as_ref()
    }
}

impl Pipeline<InputType> {
    pub fn new(task: PublicTask, reference: PrivateReference) -> Self {
        Self {
            context: Box::new(PublicContext {
                task,
                input_type: None,
                output_type: None,
                precondition: None,
                postcondition: None,
            }),
            reference: Box::new(reference),
            records: Vec::new(),
            state: Box::new(InputType),
        }
    }
}

impl<S> Pipeline<S> {
    pub fn context(&self) -> &PublicContext {
        &self.context
    }
    pub fn records(&self) -> &[StageRecord] {
        &self.records
    }

    fn with_state<T>(self, state: T) -> Pipeline<T> {
        Pipeline {
            context: self.context,
            reference: self.reference,
            records: self.records,
            state: Box::new(state),
        }
    }
}

impl<S: Stage> Pipeline<S> {
    pub async fn generate<B: GenerationBackend>(
        self,
        backend: &B,
    ) -> std::result::Result<Pipeline<Generated<S>>, Failure<Self>> {
        match S::generate(backend, &self.context).await {
            Ok(output) => Ok(self.with_state(Generated { output })),
            Err(error) => Err(Failure {
                error,
                pending: self,
            }),
        }
    }
}

impl<S: Stage> Pipeline<Generated<S>> {
    pub fn generated(&self) -> &S::Output {
        &self.state.output
    }

    pub async fn judge<B: LlmMismatchBackend>(
        self,
        backend: &B,
    ) -> std::result::Result<Judged<S>, Failure<Self>> {
        let result = backend
            .judge(JudgmentRequest {
                context: &self.context,
                stage: S::NAME,
                generated: self.state.output.as_ref(),
                reference: self.reference.for_stage(S::NAME),
            })
            .await;
        match result {
            Err(error) => Err(Failure {
                error,
                pending: self,
            }),
            Ok(judgment @ MismatchJudgment::Match { .. }) => {
                let Pipeline {
                    mut context,
                    reference,
                    mut records,
                    state,
                } = self;
                S::apply(&mut context, state.output);
                records.push(StageRecord {
                    stage: S::NAME,
                    judgment,
                    learning: None,
                });
                Ok(Judged::Match(Pipeline {
                    context,
                    reference,
                    records,
                    state: Box::new(S::next()),
                }))
            }
            Ok(MismatchJudgment::ConfirmedMismatch { reason, receipt }) => {
                let Pipeline {
                    context,
                    reference,
                    records,
                    state,
                } = self;
                Ok(Judged::AwaitingLearning(Pipeline {
                    context,
                    reference,
                    records,
                    state: Box::new(AwaitingLearning {
                        output: state.output,
                        reason,
                        judgment_receipt: receipt,
                        proposal: None,
                        receipt: None,
                    }),
                }))
            }
        }
    }
}

impl<S: Stage> Pipeline<AwaitingLearning<S>> {
    pub fn generated(&self) -> &S::Output {
        &self.state.output
    }
    pub fn reason(&self) -> &str {
        self.state.reason.as_str()
    }
    pub fn learning_receipt(&self) -> Option<&LearningReceipt> {
        self.state.receipt.as_ref()
    }

    /// Borrowing preserves the awaiting state on errors AND future cancellation.
    /// A successful proposal is retained across storage failures. Repeated successful
    /// calls are no-ops; failed/uncertain persistence is retried with the same binding.
    pub async fn learn<L: LearningBackend, P: LearningStore>(
        &mut self,
        learner: &L,
        store: &P,
    ) -> Result<()> {
        if self.state.receipt.is_some() {
            return Ok(());
        }
        if self.state.proposal.is_none() {
            let proposal = learner
                .propose(LearningRequest {
                    judgment: JudgmentRequest {
                        context: &self.context,
                        stage: S::NAME,
                        generated: self.state.output.as_ref(),
                        reference: self.reference.for_stage(S::NAME),
                    },
                    reason: &self.state.reason,
                    judgment_receipt: &self.state.judgment_receipt,
                })
                .await?;
            // Absence of a scenario skill still creates a real, bounded learning artifact.
            let artifact = match proposal {
                Some(artifact) => artifact,
                None => LearningArtifact::new(ArtifactKind::StageGuidance,
                    format!("LLM-confirmed {:?} mismatch; review required semantics and reference form: {}",
                        S::NAME, self.state.reason.as_str()).chars().take(700).collect::<String>())?,
            };
            self.state.proposal = Some(artifact);
        }
        let artifact = self.state.proposal.as_ref().expect("proposal set above");
        let persistence = store
            .persist(LearningWrite {
                task_id: self.context.task.id(),
                stage: S::NAME,
                generated: self.state.output.as_ref(),
                reason: &self.state.reason,
                judgment_receipt: &self.state.judgment_receipt,
                artifact,
            })
            .await?;
        self.state.receipt = Some(LearningReceipt {
            stage: S::NAME,
            task_id: self.context.task.id.clone(),
            generated: NonEmpty::new(self.state.output.as_ref())?,
            judgment_receipt: self.state.judgment_receipt.clone(),
            artifact: artifact.clone(),
            persistence,
        });
        Ok(())
    }

    /// This is the ONLY conversion to Learned; the acknowledgment is checked internally.
    /// Returning Self on failure preserves the pending mismatch for retry.
    pub fn into_learned(self) -> std::result::Result<Pipeline<Learned<S>>, Self> {
        if self.state.receipt.is_none() {
            return Err(self);
        }
        let Pipeline {
            context,
            reference,
            records,
            state,
        } = self;
        Ok(Pipeline {
            context,
            reference,
            records,
            state: Box::new(Learned { pending: state }),
        })
    }
}

impl<S: Stage> Pipeline<Learned<S>> {
    pub fn advance(self) -> Pipeline<S::Next> {
        let Pipeline {
            mut context,
            reference,
            mut records,
            state,
        } = self;
        let pending = state.pending;
        S::apply(&mut context, pending.output);
        records.push(StageRecord {
            stage: S::NAME,
            judgment: MismatchJudgment::ConfirmedMismatch {
                reason: pending.reason,
                receipt: pending.judgment_receipt,
            },
            learning: pending.receipt,
        });
        Pipeline {
            context,
            reference,
            records,
            state: Box::new(S::next()),
        }
    }
}

/// Completed protocol, not a claim of correct NL semantics, compilation or proof.
/// Private reference is dropped rather than returned to generation.
pub struct CompletedRun {
    context: PublicContext,
    records: Vec<StageRecord>,
}
impl CompletedRun {
    pub fn context(&self) -> &PublicContext {
        &self.context
    }
    pub fn records(&self) -> &[StageRecord] {
        &self.records
    }
}
impl Pipeline<Complete> {
    pub fn finish(self) -> CompletedRun {
        CompletedRun {
            context: *self.context,
            records: self.records,
        }
    }
}
