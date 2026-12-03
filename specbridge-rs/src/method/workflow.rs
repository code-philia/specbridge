//! Native PAPER controller: reconstruction → NLFP → library feedback, never the
//! teacher-forced four-stage protocol in `domain`.
//!
//! All adapters are trusted capabilities. In particular, public projections must
//! really be public, model adapters must honor the requested model and budgets,
//! and evaluators must check actual propositions/dependencies. This module does
//! not implement an LLM, Lean, a machine gate, or a physical-request budget journal.
//! Those belong to production adapters (including an explicitly hybrid Python
//! adapter). An absent adapter returns an error, never a fabricated prediction.
//!
//! `Controller::run` executes all selected folds and supports separately invoked
//! train/forward/evaluate/metrics steps using committed predecessors. Every fold
//! starts from the same seed bundle, and uses exactly its last training round.

#[path = "store.rs"]
mod store;
pub use store::{FileStore, RunLease};

use crate::method::domain::{NonEmpty, PublicTask};
use anyhow::{Context, Result, bail, ensure};
use futures_util::StreamExt;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    future::Future,
};

pub const SCHEMA: &str = "specbridge-paper/v1";
// Independent task capacity is separate from physical API admission.
// Aggregation and fold/round barriers stay serial.
const DEFAULT_TASK_CONCURRENCY: usize = 8;
// Three retries after the initial independent task attempt.
const TASK_MAX_ATTEMPTS: usize = 4;

async fn task_retry_delay(attempt: usize) {
    tokio::time::sleep(std::time::Duration::from_millis(500 * attempt as u64)).await;
}

fn evidence_or_retry<B: Backend>(backend: &B, result: Result<Evidence>) -> Result<Evidence> {
    match result {
        Ok(value) => Ok(value),
        Err(error) if backend.retryable_task_error(&error) => Err(error),
        Err(error) => Ok(infrastructure(error)),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Condition {
    Full,
    /// Fixed seed prompts with NLFP generation, without training or refinement.
    Predefined,
    Direct,
    NoReconstruction,
    NoNlfpRefinement,
    NoComputableFeedback,
    NoCanonicalFeedback,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Step {
    Train,
    Forward,
    Evaluate,
    Metrics,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Budgets {
    pub request_timeout_seconds: u64,
    pub proof_timeout_seconds: u64,
    pub compile_repairs: usize,
    pub testcase_repairs: usize,
    pub fixed_preparation_attempts: usize,
    pub selected_skills: usize,
    pub new_skills: usize,
    pub updated_skills: usize,
    pub skill_chars: usize,
}
impl Default for Budgets {
    fn default() -> Self {
        Self {
            request_timeout_seconds: 180,
            proof_timeout_seconds: 120,
            compile_repairs: 2,
            testcase_repairs: 1,
            fixed_preparation_attempts: 2,
            selected_skills: 5,
            new_skills: 3,
            updated_skills: 20,
            skill_chars: 6000,
        }
    }
}

/// Rust-owned schema; deliberately does not silently accept Python configuration.
/// `paper_protocol` requires CLEVER-161, five folds, five rounds and a paper model.
/// Smaller runs must explicitly identify themselves as infrastructure/smoke runs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: NonEmpty,
    pub dataset: NonEmpty,
    pub source_revision: NonEmpty,
    pub model: NonEmpty,
    pub prover_model: NonEmpty,
    pub adapter_revision: NonEmpty,
    pub condition: Condition,
    pub paper_protocol: bool,
    pub folds: usize,
    pub rounds: usize,
    pub only_folds: Option<Vec<usize>>,
    pub shuffle_seed: u64,
    pub few_shot_count: usize,
    pub fixed_positive: usize,
    pub fixed_negative: usize,
    pub training_positive: usize,
    pub training_negative: usize,
    pub allow_partial_fixed: bool,
    pub skip_fixed_preparation: bool,
    pub budgets: Budgets,
}
impl Config {
    pub fn validate(&self, tasks: usize) -> Result<()> {
        ensure!(self.schema.as_str() == SCHEMA, "unsupported paper schema");
        ensure!(
            self.folds >= 2 && self.folds <= tasks,
            "fold count must be in 2..=task count"
        );
        ensure!(
            (1..=100).contains(&self.rounds),
            "rounds must be in 1..=100"
        );
        ensure!(
            self.fixed_positive > 0 && self.fixed_negative > 0,
            "fixed inputs need both polarities"
        );
        ensure!(
            self.training_positive > 0 && self.training_negative > 0,
            "training tests need both polarities"
        );
        let b = &self.budgets;
        ensure!(
            b.request_timeout_seconds > 0
                && b.proof_timeout_seconds > 0
                && b.fixed_preparation_attempts > 0,
            "invalid time/preparation budget"
        );
        ensure!(
            b.selected_skills > 0 && b.skill_chars > 0,
            "invalid skill budget"
        );
        ensure!(
            b.compile_repairs <= 100
                && b.testcase_repairs <= 100
                && b.fixed_preparation_attempts <= 100,
            "repair/preparation budget exceeds 100"
        );
        ensure!(
            b.request_timeout_seconds <= 86400 && b.proof_timeout_seconds <= 86400,
            "timeout exceeds one day"
        );
        ensure!(
            !self.allow_partial_fixed || !self.paper_protocol || self.only_folds.is_some(),
            "partial fixed inputs in paper protocol require an explicit selected-fold staged run"
        );
        if let Some(folds) = &self.only_folds {
            ensure!(
                !folds.is_empty()
                    && folds.iter().all(|f| *f < self.folds)
                    && folds.iter().collect::<BTreeSet<_>>().len() == folds.len(),
                "invalid selected folds"
            );
        }
        let smallest_train = tasks - tasks.div_ceil(self.folds);
        if self.condition == Condition::Direct {
            ensure!(
                self.few_shot_count > 0 && self.few_shot_count <= smallest_train,
                "few-shot pool too small"
            );
        }
        if self.paper_protocol {
            ensure!(
                self.dataset.as_str() == "clever" && self.folds >= 2 && self.rounds >= 1,
                "paper protocol requires CLEVER with at least two folds"
            );
            // A full 161-task/5-fold/5-round run is the publication-scale
            // protocol. Smaller paper-shaped runs are explicitly exploratory
            // smoke tests and must not be reported as the paper table.
            if tasks == 161 {
                ensure!(
                    self.folds == 5
                        && (self.rounds == 5
                            || (self.rounds == 1 && self.only_folds == Some(vec![0]))),
                    "CLEVER-161 paper scale requires five folds and five rounds, except explicit fold0 one-round staged training"
                );
            }
            ensure!(
                matches!(
                    self.model.as_str(),
                    "gpt-5.4" | "deepseek-v3.2" | "gemini-3.1-pro-preview" | "gpt-6-luna"
                ),
                "not a paper model"
            );
            ensure!(
                self.condition != Condition::Direct || self.few_shot_count == 2,
                "paper baseline uses two examples"
            );
        }
        Ok(())
    }
}

/// No Debug/Serialize: private payloads are exposed only through explicit trusted
/// training/evaluator requests. Revision must identify ALL reference/oracle data.
pub struct Reference {
    revision: NonEmpty,
    formal_spec: NonEmpty,
    canonical_python: Option<NonEmpty>,
}
impl Reference {
    pub fn new(
        revision: NonEmpty,
        formal_spec: NonEmpty,
        canonical_python: Option<NonEmpty>,
    ) -> Self {
        Self {
            revision,
            formal_spec,
            canonical_python,
        }
    }
    pub fn revision(&self) -> &str {
        self.revision.as_str()
    }
    pub fn formal_spec(&self) -> &str {
        self.formal_spec.as_str()
    }
    pub fn canonical_python(&self) -> Option<&str> {
        self.canonical_python.as_ref().map(NonEmpty::as_str)
    }
}
pub struct Task {
    pub public: PublicTask,
    pub reference: Reference,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Prompts {
    pub encoder: NonEmpty,
    pub generator: NonEmpty,
    pub decoder: NonEmpty,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Skill {
    pub id: NonEmpty,
    pub content: NonEmpty,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Bundle {
    pub fold: usize,
    pub round: usize,
    pub training_ids: Vec<String>,
    pub prompts: Prompts,
    pub skills: Vec<Skill>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    Reconstruction,
    Library,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Candidate {
    pub nlfp: NonEmpty,
    pub spec: NonEmpty,
}

/// UNKNOWN/search failure and infrastructure failure are never counterexamples.
/// A negative proof must include the actual negated proposition in evidence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum Evidence {
    Pass {
        receipt: NonEmpty,
        evidence: NonEmpty,
    },
    Fail {
        receipt: NonEmpty,
        evidence: NonEmpty,
    },
    Unknown {
        reason: NonEmpty,
    },
    InfrastructureError {
        reason: NonEmpty,
    },
    Missing {
        reason: NonEmpty,
    },
    NotAttempted {
        reason: NonEmpty,
    },
}
/// An immutable proof request failed compilation. Resampling fixed inputs is
/// unrelated to repairing that request.
#[derive(Debug)]
pub struct ProofCompileError(pub String);

impl std::fmt::Display for ProofCompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "proof_compile_error: {}", self.0)
    }
}

impl std::error::Error for ProofCompileError {}

fn infrastructure(error: anyhow::Error) -> Evidence {
    Evidence::InfrastructureError {
        reason: message(error),
    }
}
fn message(error: anyhow::Error) -> NonEmpty {
    NonEmpty::new(format!("{error:#}")).expect("formatted error is nonempty")
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestCase {
    pub id: NonEmpty,
    pub positive: bool,
    /// Explicit serialized I/O / proposition, interpreted by the trusted evaluator.
    pub input_output: NonEmpty,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValidatedCase {
    pub case: TestCase,
    pub validation: Evidence,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FixedInputs {
    pub cases: Vec<ValidatedCase>,
}
impl FixedInputs {
    pub fn validate(&self, config: &Config) -> Result<()> {
        self.validate_with_unknown(config, false)
    }
    fn validate_with_unknown(&self, config: &Config, supplied: bool) -> Result<()> {
        ensure!(
            self.cases
                .iter()
                .map(|c| c.case.id.as_str())
                .collect::<BTreeSet<_>>()
                .len()
                == self.cases.len(),
            "duplicate fixed case IDs"
        );
        ensure!(
            self.cases
                .iter()
                .all(|c| matches!(c.validation, Evidence::Pass { .. })
                    || supplied && matches!(c.validation, Evidence::Unknown { .. })),
            "fixed labels or typed values remain unvalidated"
        );
        let positive = self.cases.iter().filter(|c| c.case.positive).count();
        let negative = self.cases.iter().filter(|c| !c.case.positive).count();
        if config.paper_protocol {
            ensure!(
                positive == config.fixed_positive && negative == config.fixed_negative,
                "paper fixed input count mismatch"
            );
        } else {
            ensure!(
                positive >= config.fixed_positive && negative >= config.fixed_negative,
                "fixed input polarity/count coverage missing"
            );
        }
        Ok(())
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case", deny_unknown_fields)]
pub enum FrozenInputs {
    Ready { inputs: FixedInputs },
    Unavailable { reason: NonEmpty },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Feedback {
    pub alignment: Evidence,
    pub compilation: Evidence,
    pub computable: Option<Evidence>,
    pub canonical: Option<Evidence>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrainingRecord {
    pub task_id: String,
    pub candidate: Option<Candidate>,
    pub feedback: Option<Feedback>,
    pub suggestion: Option<NonEmpty>,
    pub error: Option<NonEmpty>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Aggregate {
    pub prompts: Prompts,
    pub skill_updates: Vec<Skill>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PhaseArtifact {
    pub phase: Phase,
    pub round: usize,
    pub records: Vec<TrainingRecord>,
    pub aggregate: Aggregate,
    pub bundle: Bundle,
}

/// Per-fold routing/budgets; model selection is shared for prediction/refinement.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub config: &'a Config,
    pub fold: usize,
    pub round: usize,
}
/// Public-only generation/repair input. No fixed evaluation cases or references.
#[derive(Serialize)]
pub struct GenerationInput<'a> {
    pub task: &'a PublicTask,
    pub prompts: &'a Prompts,
    pub skills: &'a [Skill],
}
pub struct ReconstructionInput<'a> {
    pub task: &'a PublicTask,
    pub reference_spec: &'a str,
    pub prompts: &'a Prompts,
}
/// Training feedback capabilities are separate from public inference feedback.
pub struct AlignmentInput<'a> {
    pub task: &'a PublicTask,
    pub reference_spec: &'a str,
    /// Private executable intent evidence, available to the evaluator only.
    pub reference_program: Option<&'a str>,
    pub candidate: &'a Candidate,
}
/// Training-only comparison of the same positive/negative propositions against
/// the reference and generated specs, including under `NoCanonicalFeedback`.
/// UNKNOWN on either side remains unresolved, never a semantic counterexample.
/// Canonical program source is a separate capability. Forward feedback instead
/// uses `Backend::public_test_feedback`, which receives no reference.
pub struct ComputableInput<'a> {
    pub task: &'a PublicTask,
    pub reference_spec: &'a str,
    pub candidate: &'a Candidate,
    pub tests: &'a [TestCase],
}
pub struct CanonicalInput<'a> {
    pub task: &'a PublicTask,
    pub candidate: &'a Candidate,
    pub canonical_python: &'a str,
}
pub struct DirectExample<'a> {
    pub task: &'a PublicTask,
    pub spec: &'a str,
}
pub struct DirectInput<'a> {
    pub task: &'a PublicTask,
    pub examples: Vec<DirectExample<'a>>,
    pub chain_of_thought: bool,
}

/// Trusted model/tool adapter. Default methods explicitly reject unsupported
/// operations. No fixture is installed in production. Each physical request must
/// pass the application's shared gates and durable budget accounting.
pub trait Backend: Sync {
    fn identity(&self) -> &str;
    /// Only exhausted transient model transport errors permit replaying one
    /// independent task. Semantic/Lean/storage errors remain terminal evidence.
    fn retryable_task_error(&self, _error: &anyhow::Error) -> bool {
        false
    }
    fn reconstruct(
        &self,
        _scope: Scope<'_>,
        _input: ReconstructionInput<'_>,
    ) -> impl Future<Output = Result<NonEmpty>> + Send {
        async { bail!("unsupported: reconstruction adapter") }
    }
    fn encode(
        &self,
        _scope: Scope<'_>,
        _input: GenerationInput<'_>,
    ) -> impl Future<Output = Result<NonEmpty>> + Send {
        async { bail!("unsupported: NLFP generation adapter") }
    }
    fn decode(
        &self,
        _scope: Scope<'_>,
        _task: &PublicTask,
        _prompts: &Prompts,
        _nlfp: &NonEmpty,
    ) -> impl Future<Output = Result<NonEmpty>> + Send {
        async { bail!("unsupported: NLFP decoder adapter") }
    }
    /// Decode with the same selected public skills used by encoding and repair.
    /// The default preserves adapters that implement the original decode API.
    fn decode_with_skills(
        &self,
        scope: Scope<'_>,
        input: GenerationInput<'_>,
        nlfp: &NonEmpty,
    ) -> impl Future<Output = Result<NonEmpty>> + Send {
        self.decode(scope, input.task, input.prompts, nlfp)
    }
    fn training_tests(
        &self,
        _scope: Scope<'_>,
        _task: &PublicTask,
        _candidate: &Candidate,
    ) -> impl Future<Output = Result<Vec<TestCase>>> + Send {
        async { bail!("unsupported: training testcase adapter") }
    }
    fn training_tests_with_canonical(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
        _canonical_python: Option<&str>,
    ) -> impl Future<Output = Result<Vec<TestCase>>> + Send {
        self.training_tests(scope, task, candidate)
    }
    fn alignment(
        &self,
        _scope: Scope<'_>,
        _input: &AlignmentInput<'_>,
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: training alignment adapter") }
    }
    fn compile(
        &self,
        _scope: Scope<'_>,
        _task: &PublicTask,
        _candidate: &Candidate,
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: compilation adapter") }
    }
    fn computable_feedback(
        &self,
        _scope: Scope<'_>,
        _input: &ComputableInput<'_>,
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: computable feedback adapter") }
    }
    fn canonical_feedback(
        &self,
        _scope: Scope<'_>,
        _input: &CanonicalInput<'_>,
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: canonical feedback adapter") }
    }
    fn paper_python_feedback(
        &self,
        _input: &EvaluationInput<'_>,
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: paper Python feedback adapter") }
    }
    fn aggregate(
        &self,
        _scope: Scope<'_>,
        _phase: Phase,
        _bundle: &Bundle,
        _records: &[TrainingRecord],
    ) -> impl Future<Output = Result<Aggregate>> + Send {
        async { bail!("unsupported: refinement/library aggregation adapter") }
    }
    fn direct(
        &self,
        _scope: Scope<'_>,
        _input: DirectInput<'_>,
    ) -> impl Future<Output = Result<NonEmpty>> + Send {
        async { bail!("unsupported: direct few-shot CoT adapter") }
    }
    /// Optional inference repair operates ONLY on public input and fresh model
    /// tests. Independent fixed tests and private reference are never available.
    /// Implementations must honor compile/test repair budgets and ablation.
    fn repair(
        &self,
        _scope: Scope<'_>,
        _input: GenerationInput<'_>,
        _candidate: &Candidate,
        _feedback: &Feedback,
    ) -> impl Future<Output = Result<Candidate>> + Send {
        async { bail!("unsupported: public inference repair adapter") }
    }
    fn public_test_feedback(
        &self,
        _scope: Scope<'_>,
        _task: &PublicTask,
        _candidate: &Candidate,
        _tests: &[TestCase],
    ) -> impl Future<Output = Result<Evidence>> + Send {
        async { bail!("unsupported: public testcase feedback adapter") }
    }
}

/// Explicit placeholder for integrations without native model operations.
/// Every operation returns `unsupported`; it is never a successful stub.
pub struct UnsupportedBackend {
    pub revision: NonEmpty,
}
impl Backend for UnsupportedBackend {
    fn identity(&self) -> &str {
        self.revision.as_str()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Channel {
    Alignment,
    Computable,
    Proof,
}
impl Channel {
    pub const ALL: [Self; 3] = [Self::Alignment, Self::Computable, Self::Proof];
}
/// Reference capability stays in the independent evaluator, including fixed
/// preparation. Never pass it to a prediction/refinement adapter.
#[derive(Clone, Copy)]
pub struct EvaluationInput<'a> {
    pub task: &'a PublicTask,
    pub reference: &'a Reference,
    pub candidate: &'a NonEmpty,
    pub fixed: Option<&'a FixedInputs>,
}
pub trait Evaluator: Sync {
    fn identity(&self) -> &str;
    fn retryable_task_error(&self, _error: &anyhow::Error) -> bool {
        false
    }
    /// Propose/load cases then explicitly prove BOTH labels on reference. A Pass
    /// receipt attests actual proposition, encoding, toolchain/dependency audit.
    fn prepare_fixed(
        &self,
        config: &Config,
        task: &PublicTask,
        reference: &Reference,
        attempt: usize,
        previous_error: Option<&str>,
    ) -> impl Future<Output = Result<FixedInputs>> + Send;
    fn evaluate(
        &self,
        scope: Scope<'_>,
        channel: Channel,
        input: EvaluationInput<'_>,
    ) -> impl Future<Output = Result<Evidence>> + Send;
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Endpoint {
    pub task_id: String,
    pub fold: usize,
    pub training_round: Option<usize>,
    pub example_ids: Vec<String>,
    pub nlfp: Option<NonEmpty>,
    pub spec: Option<NonEmpty>,
    pub error: Option<NonEmpty>,
    pub repair_feedback: Vec<Feedback>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvaluationRecord {
    pub task_id: String,
    pub fold: usize,
    pub alignment: Evidence,
    pub computable: Evidence,
    pub proof: Evidence,
    #[serde(default)]
    pub case_evaluations: Vec<CaseEvaluation>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseEvaluation {
    pub case_id: String,
    pub positive: bool,
    pub computable: Evidence,
    pub proof: Evidence,
}
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counts {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub unknown: usize,
    pub infrastructure_error: usize,
    pub missing: usize,
    pub not_attempted: usize,
}
impl Counts {
    fn add(&mut self, evidence: &Evidence) {
        self.total += 1;
        match evidence {
            Evidence::Pass { .. } => self.passed += 1,
            Evidence::Fail { .. } => self.failed += 1,
            Evidence::Unknown { .. } => self.unknown += 1,
            Evidence::InfrastructureError { .. } => self.infrastructure_error += 1,
            Evidence::Missing { .. } => self.missing += 1,
            Evidence::NotAttempted { .. } => self.not_attempted += 1,
        }
    }
    pub fn pass_rate(&self) -> f64 {
        if self.total == 0 {
            0.0
        } else {
            self.passed as f64 / self.total as f64
        }
    }
    pub fn decided_coverage(&self) -> f64 {
        if self.total == 0 {
            0.0
        } else {
            (self.passed + self.failed) as f64 / self.total as f64
        }
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Metrics {
    pub alignment: Counts,
    pub computable: Counts,
    pub proof: Counts,
    #[serde(default)]
    pub computable_cases: Counts,
    #[serde(default)]
    pub proof_cases: Counts,
    pub endpoints: usize,
    pub generation_errors: usize,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Report {
    pub schema: String,
    pub partitions: Vec<Vec<String>>,
    pub bundles: Vec<Bundle>,
    pub endpoints: Vec<Endpoint>,
    pub evaluations: Vec<EvaluationRecord>,
    pub metrics: Option<Metrics>,
}

/// Exact serialized input binding; deliberately no weak/noncryptographic digest.
/// Reference/source/adapter revisions are caller-attested, NOT verified hashes.
/// Production integration must attest real revisions, gate and request accounting.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub struct Binding {
    pub identity: Value,
    pub predecessor: Value,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StoredArtifact {
    pub binding: Binding,
    pub payload: Value,
}
/// Trusted persistence integration. Immutable names, exact binding checks, atomic
/// durable writes, exclusive run ownership; errors must not acknowledge success.
/// Payloads include complete bundles, endpoints, feedback and error records.
pub trait Store: Sync {
    fn load(&self, name: &str) -> impl Future<Output = Result<Option<StoredArtifact>>> + Send;
    fn commit(
        &self,
        name: &str,
        artifact: &StoredArtifact,
    ) -> impl Future<Output = Result<()>> + Send;
}

/// A complete, validated snapshot of independently prepared fixed inputs.
/// Only the controller can construct one from a trusted source store.
pub struct SharedFixedInputs {
    identity: Value,
    artifacts: BTreeMap<usize, StoredArtifact>,
}

pub struct Controller {
    config: Config,
    tasks: Vec<Task>,
    seed: Prompts,
    partitions: Vec<Vec<usize>>,
    imported_bundle: Option<Bundle>,
    task_concurrency: usize,
}

impl Controller {
    pub fn new(config: Config, tasks: Vec<Task>, seed: Prompts) -> Result<Self> {
        config.validate(tasks.len())?;
        let ids: BTreeSet<_> = tasks.iter().map(|t| t.public.id()).collect();
        ensure!(ids.len() == tasks.len(), "duplicate task IDs");
        ensure!(
            ids.iter().all(|id| *id == id.trim()),
            "task IDs have surrounding whitespace"
        );
        let mut order: Vec<_> = (0..tasks.len()).collect();
        stable_shuffle(&mut order, config.shuffle_seed);
        let mut partitions = vec![vec![]; config.folds];
        for (i, task) in order.into_iter().enumerate() {
            partitions[i % config.folds].push(task);
        }
        let task_concurrency = tasks.len().max(1);
        Ok(Self {
            config,
            tasks,
            seed,
            partitions,
            task_concurrency,
            imported_bundle: None,
        })
    }
    pub fn with_imported_bundle(mut self, bundle: Bundle) -> Result<Self> {
        ensure!(
            bundle.round > 0,
            "imported bundle must be a refined round bundle"
        );
        ensure!(
            !bundle.training_ids.is_empty(),
            "imported bundle has no training provenance"
        );
        self.imported_bundle = Some(bundle);
        Ok(self)
    }
    /// Production scheduling admits every task in the current fold/cohort.
    /// The actual resource boundaries are the shared LLM and Lean gates.
    pub fn task_concurrency(&self) -> usize {
        self.task_concurrency
    }
    pub fn with_task_concurrency(mut self, limit: usize) -> Result<Self> {
        ensure!(limit > 0, "task concurrency must be positive");
        self.task_concurrency = limit;
        Ok(self)
    }
    pub fn config(&self) -> &Config {
        &self.config
    }
    pub fn fold_count(&self) -> usize {
        self.partitions.len()
    }

    pub fn partitions(&self) -> Vec<Vec<String>> {
        self.partitions
            .iter()
            .map(|p| {
                p.iter()
                    .map(|i| self.tasks[*i].public.id().to_owned())
                    .collect()
            })
            .collect()
    }

    async fn prepare_fixed<E: Evaluator>(&self, evaluator: &E, index: usize) -> FrozenInputs {
        let task = &self.tasks[index];
        let mut last_error = None;
        let mut ready = None;
        for attempt in 0..self.config.budgets.fixed_preparation_attempts {
            let mut result = None;
            for task_attempt in 1..=TASK_MAX_ATTEMPTS {
                let outcome = evaluator
                    .prepare_fixed(
                        &self.config,
                        &task.public,
                        &task.reference,
                        attempt,
                        last_error.as_ref().map(NonEmpty::as_str),
                    )
                    .await;
                let retryable = outcome
                    .as_ref()
                    .err()
                    .is_some_and(|error| evaluator.retryable_task_error(error));
                result = Some(outcome);
                if !retryable || task_attempt == TASK_MAX_ATTEMPTS {
                    break;
                }
                task_retry_delay(task_attempt).await;
            }
            let result = result.expect("task retry loop executes at least once");
            match result.and_then(|v| {
                v.validate(&self.config)?;
                Ok(v)
            }) {
                Ok(inputs) => {
                    ready = Some(inputs);
                    break;
                }
                Err(error) => {
                    let terminal = error.is::<ProofCompileError>();
                    last_error = Some(message(error));
                    if terminal {
                        break;
                    }
                }
            }
        }
        match ready {
            Some(inputs) => FrozenInputs::Ready { inputs },
            None => FrozenInputs::Unavailable {
                reason: last_error.expect("positive preparation attempts"),
            },
        }
    }

    fn identity(&self, evaluator: &impl Evaluator, seed: &Prompts) -> Value {
        serde_json::json!({"schema": SCHEMA, "config": self.config, "seed": seed,
            "scheduling": {"revision": "transient-task-three-retries-v7", "task_concurrency": self.task_concurrency, "fixed_completion": "unordered_with_incremental_ordered_commit", "task_attempts": TASK_MAX_ATTEMPTS},
            "endpoint_readiness": "exact-source-compilation-v1",
            "tasks": self.tasks.iter().map(|t| serde_json::json!({"public": t.public, "reference_revision": t.reference.revision()})).collect::<Vec<_>>(),
            "partitions": self.partitions(), "evaluator": evaluator.identity()})
    }

    fn selected_folds(&self) -> Vec<usize> {
        self.config
            .only_folds
            .clone()
            .unwrap_or_else(|| (0..self.config.folds).collect())
    }

    fn fixed_binding(&self, identity: &Value, index: usize) -> Binding {
        let task = &self.tasks[index];
        Binding {
            identity: identity.clone(),
            predecessor: serde_json::json!({"task_id": task.public.id(), "reference_revision": task.reference.revision()}),
        }
    }

    fn validate_frozen(&self, index: usize, value: &FrozenInputs, supplied: bool) -> Result<()> {
        match value {
            FrozenInputs::Ready { inputs } => inputs.validate_with_unknown(&self.config, supplied),
            FrozenInputs::Unavailable { reason } => {
                ensure!(
                    self.config.allow_partial_fixed,
                    "fixed preparation unavailable for {}: {}",
                    self.tasks[index].public.id(),
                    reason.as_str()
                );
                Ok(())
            }
        }
    }

    /// Reads a complete frozen set from an independently prepared run. The caller
    /// identifies the intended source run and supplies its expected seed. Hold a
    /// source lease during the load. Reference revisions must attest exact private
    /// inputs, and config/adapter revisions must attest the underlying sources.
    pub async fn load_shared_fixed<E: Evaluator, S: Store>(
        &self,
        evaluator: &E,
        source: &S,
        source_seed: &Prompts,
    ) -> Result<SharedFixedInputs> {
        let identity = self.identity(evaluator, source_seed);
        let stored = source
            .load("identity")
            .await?
            .context("missing fixed source run identity")?;
        ensure!(
            stored.binding.identity == identity
                && stored.binding.predecessor == Value::Null
                && stored.payload == identity,
            "fixed source experiment identity mismatch"
        );
        let mut artifacts = BTreeMap::new();
        for fold in self.selected_folds() {
            for &index in &self.partitions[fold] {
                let name = format!("fixed/{index}");
                let artifact = source
                    .load(&name)
                    .await?
                    .with_context(|| format!("missing fixed source artifact: {name}"))?;
                ensure!(
                    artifact.binding == self.fixed_binding(&identity, index),
                    "fixed source checkpoint binding mismatch: {name}"
                );
                let value = serde_json::from_value(artifact.payload.clone())
                    .with_context(|| format!("invalid fixed source artifact: {name}"))?;
                self.validate_frozen(index, &value, false)
                    .with_context(|| format!("invalid fixed source artifact: {name}"))?;
                artifacts.insert(index, artifact);
            }
        }
        Ok(SharedFixedInputs {
            identity,
            artifacts,
        })
    }

    /// Executes selected folds; an omitted step requires its committed artifact.
    /// The store must be exclusively leased for this whole call. FileStore gives
    /// that ownership through `acquire`; parent stores must provide the equivalent.
    pub async fn run<B: Backend, E: Evaluator, S: Store>(
        &self,
        backend: &B,
        evaluator: &E,
        store: &S,
        steps: &[Step],
        resume: bool,
    ) -> Result<Report> {
        self.run_inner(backend, evaluator, store, steps, resume, None, None)
            .await
    }

    /// Run against an independently labeled, immutable fixed suite. The
    /// caller owns label provenance; no fixed proposals or reference proofs
    /// are generated here.
    pub async fn run_with_fixed_inputs<B: Backend, E: Evaluator, S: Store>(
        &self,
        backend: &B,
        evaluator: &E,
        store: &S,
        steps: &[Step],
        resume: bool,
        supplied: &BTreeMap<usize, FixedInputs>,
    ) -> Result<Report> {
        self.run_inner(
            backend,
            evaluator,
            store,
            steps,
            resume,
            None,
            Some(supplied),
        )
        .await
    }

    /// Uses only the validated frozen set for evaluation inputs. The destination
    /// follows the same exclusive lease and resume rules as `run`.
    pub async fn run_with_shared_fixed<B: Backend, E: Evaluator, S: Store>(
        &self,
        backend: &B,
        evaluator: &E,
        store: &S,
        steps: &[Step],
        resume: bool,
        shared: &SharedFixedInputs,
    ) -> Result<Report> {
        self.run_inner(backend, evaluator, store, steps, resume, Some(shared), None)
            .await
    }

    /// Evaluate already committed endpoints without running forward, training, or repair.
    /// The caller supplies the source identity after validating its artifact bindings.
    pub async fn evaluate_existing<E: Evaluator, S: Store>(
        &self,
        evaluator: &E,
        store: &S,
        source_identity: Value,
        endpoints: &BTreeMap<usize, Endpoint>,
        bundles: &BTreeMap<usize, Bundle>,
        fixed: &BTreeMap<usize, FixedInputs>,
        checkpoint: &BTreeMap<usize, EvaluationRecord>,
    ) -> Result<Report> {
        ensure!(
            endpoints.len() == self.tasks.len()
                && endpoints.keys().copied().eq(0..self.tasks.len()),
            "existing endpoint set must cover every selected task exactly"
        );
        ensure!(
            bundles.len() == self.config.folds && bundles.keys().copied().eq(0..self.config.folds),
            "existing endpoint source must provide every fold bundle"
        );
        ensure!(
            fixed.len() == self.tasks.len() && fixed.keys().copied().eq(0..self.tasks.len()),
            "existing evaluation suite must cover every selected task exactly"
        );
        ensure!(
            checkpoint.keys().all(|index| *index < self.tasks.len()),
            "evaluation checkpoint index out of range"
        );
        ensure!(
            evaluator.identity() == self.config.adapter_revision.as_str(),
            "evaluator identity mismatch"
        );

        let mut identity = self.identity(evaluator, &self.seed);
        identity["source_endpoint_identity"] = source_identity;
        save(
            store,
            "identity",
            Binding {
                identity: identity.clone(),
                predecessor: Value::Null,
            },
            &identity,
        )
        .await?;

        let mut evaluations_by_index = vec![None; self.tasks.len()];
        let mut pending = Vec::new();
        for (fold, indices) in self.partitions.iter().enumerate() {
            let bundle = &bundles[&fold];
            ensure!(bundle.fold == fold, "bundle fold binding mismatch");
            for &index in indices {
                let task = &self.tasks[index];
                let endpoint = &endpoints[&index];
                let inputs = &fixed[&index];
                ensure!(
                    endpoint.task_id == task.public.id() && endpoint.fold == fold,
                    "endpoint identity or fold binding mismatch for task {index}"
                );
                let name = format!("fold/{fold}/evaluation/{index}");
                let binding = Binding {
                    identity: identity.clone(),
                    predecessor: serde_json::json!({"endpoint": endpoint, "fixed": inputs}),
                };
                let local: Option<EvaluationRecord> = load(store, &name, &binding).await?;
                let imported = checkpoint.get(&index);
                if let Some(saved) = local.as_ref().or(imported) {
                    ensure!(
                        saved.task_id == task.public.id() && saved.fold == fold,
                        "evaluation checkpoint binding mismatch: {name}"
                    );
                    if let (Some(local), Some(imported)) = (&local, imported) {
                        ensure!(local == imported, "evaluation checkpoint conflict: {name}");
                    }
                    if local.is_none() {
                        // Carry imported records into this run so its checkpoint is self-contained.
                        save(store, &name, binding, saved).await?;
                    }
                    evaluations_by_index[index] = Some(saved.clone());
                } else {
                    pending.push((index, task, bundle, endpoint, inputs, name, binding));
                }
            }
        }
        pending.sort_unstable_by_key(|entry| entry.0);
        let work = futures_util::stream::iter(pending.into_iter().map(
            |(index, task, bundle, endpoint, inputs, name, binding)| async move {
                let frozen = FrozenInputs::Ready {
                    inputs: inputs.clone(),
                };
                let record = self
                    .evaluate(evaluator, task, bundle, endpoint, &frozen)
                    .await;
                save(store, &name, binding, &record).await?;
                Ok::<_, anyhow::Error>((index, record))
            },
        ))
        .buffer_unordered(self.task_concurrency);
        futures_util::pin_mut!(work);
        while let Some(result) = work.next().await {
            let (index, record) = result?;
            evaluations_by_index[index] = Some(record);
        }

        let mut report = Report {
            schema: SCHEMA.to_owned(),
            partitions: self.partitions(),
            bundles: bundles.values().cloned().collect(),
            endpoints: endpoints.values().cloned().collect(),
            evaluations: evaluations_by_index
                .into_iter()
                .map(|record| record.expect("missing evaluation result"))
                .collect(),
            metrics: None,
        };
        let mut metrics = Metrics {
            endpoints: report.endpoints.len(),
            generation_errors: report
                .endpoints
                .iter()
                .filter(|endpoint| endpoint.error.is_some())
                .count(),
            ..Metrics::default()
        };
        for record in &report.evaluations {
            metrics.alignment.add(&record.alignment);
            metrics.computable.add(&record.computable);
            metrics.proof.add(&record.proof);
            for case in &record.case_evaluations {
                metrics.computable_cases.add(&case.computable);
                metrics.proof_cases.add(&case.proof);
            }
        }
        save(
            store,
            "metrics",
            Binding {
                identity,
                predecessor: serde_json::json!({
                    "endpoints": report.endpoints,
                    "evaluations": report.evaluations
                }),
            },
            &metrics,
        )
        .await?;
        report.metrics = Some(metrics);
        Ok(report)
    }

    async fn run_inner<B: Backend, E: Evaluator, S: Store>(
        &self,
        backend: &B,
        evaluator: &E,
        store: &S,
        steps: &[Step],
        resume: bool,
        shared: Option<&SharedFixedInputs>,
        supplied: Option<&BTreeMap<usize, FixedInputs>>,
    ) -> Result<Report> {
        ensure!(
            !steps.is_empty() && steps.windows(2).all(|w| w[0] < w[1]),
            "steps must be unique and ordered"
        );
        ensure!(
            backend.identity() == self.config.adapter_revision.as_str(),
            "model adapter identity mismatch"
        );
        ensure!(
            !evaluator.identity().trim().is_empty(),
            "evaluator identity missing"
        );
        let mut identity = self.identity(evaluator, &self.seed);
        let forward_only = self.config.condition == Condition::Predefined
            && steps.len() == 1
            && steps[0] == Step::Forward;
        if forward_only {
            identity["forward_only"] = serde_json::json!(true);
        }
        if let Some(supplied) = supplied {
            ensure!(
                supplied.len() == self.tasks.len()
                    && supplied.keys().copied().eq(0..self.tasks.len()),
                "supplied fixed suite must cover every selected task exactly"
            );
            for inputs in supplied.values() {
                inputs.validate_with_unknown(&self.config, true)?;
            }
            identity["fixed_source"] =
                serde_json::json!({"kind":"supplied-labeled-v1","inputs":supplied});
        }
        if let Some(shared) = shared {
            let mut expected = identity.clone();
            expected["seed"] = shared.identity["seed"].clone();
            ensure!(
                expected == shared.identity,
                "fixed source does not match consuming controller identity"
            );
            identity["fixed_source"] = serde_json::json!("shared-frozen-v1");
        }
        let binding = Binding {
            identity: identity.clone(),
            predecessor: Value::Null,
        };
        match store.load("identity").await? {
            Some(old) => {
                ensure!(resume, "run already exists; resume required");
                ensure!(
                    old.binding == binding && old.payload == identity,
                    "experiment identity mismatch"
                );
            }
            None => {
                ensure!(!resume, "cannot resume a missing run identity");
                store
                    .commit(
                        "identity",
                        &StoredArtifact {
                            binding,
                            payload: identity.clone(),
                        },
                    )
                    .await?;
            }
        }
        if let Some(shared) = shared {
            // Pin all original payloads before admitting any copied checkpoint.
            // Their individual bindings are fully determined by source identity and index.
            let payloads: BTreeMap<_, _> = shared
                .artifacts
                .iter()
                .map(|(index, artifact)| (index, &artifact.payload))
                .collect();
            save(
                store,
                "fixed-source",
                Binding {
                    identity: identity.clone(),
                    predecessor: shared.identity.clone(),
                },
                &payloads,
            )
            .await?;
        }
        let selected = self.selected_folds();
        // Freeze ALL selected evaluation inputs before the first training call. Loads and
        // commits remain ordered; only independent preparations overlap. This keeps store
        // writes deterministic while allowing independent preparations to use the configured task slots.
        let mut fixed = BTreeMap::new();
        let mut missing = Vec::new();
        if !forward_only && !self.config.skip_fixed_preparation {
            for &fold in &selected {
                for &index in &self.partitions[fold] {
                    let name = format!("fixed/{index}");
                    let value = if let Some(shared) = shared {
                        let artifact = &shared.artifacts[&index];
                        // Immutable commit compares the full source binding and payload
                        // on resume, and copies them verbatim into a fresh destination.
                        store.commit(&name, artifact).await?;
                        Some(serde_json::from_value(artifact.payload.clone())?)
                    } else if let Some(supplied) = supplied {
                        let value = FrozenInputs::Ready {
                            inputs: supplied[&index].clone(),
                        };
                        save(store, &name, self.fixed_binding(&identity, index), &value).await?;
                        Some(value)
                    } else {
                        let binding = self.fixed_binding(&identity, index);
                        load(store, &name, &binding).await?
                    };
                    if let Some(value) = value {
                        self.validate_frozen(index, &value, supplied.is_some())?;
                        fixed.insert(index, value);
                    } else {
                        missing.push(index);
                    }
                }
            }
            let preparations = futures_util::stream::iter(missing.iter().copied().enumerate().map(
                |(position, index)| async move {
                    (position, self.prepare_fixed(evaluator, index).await)
                },
            ))
            .buffer_unordered(self.task_concurrency);
            futures_util::pin_mut!(preparations);
            // Refill even when an earlier task is slow. Persist the completed prefix
            // before awaiting the rest of the batch so cancellation preserves it.
            let mut pending = BTreeMap::new();
            let mut next = 0;
            while let Some((position, value)) = preparations.next().await {
                pending.insert(position, value);
                while let Some(value) = pending.remove(&next) {
                    let index = missing[next];
                    self.validate_frozen(index, &value, false)?;
                    let name = format!("fixed/{index}");
                    save(store, &name, self.fixed_binding(&identity, index), &value).await?;
                    fixed.insert(index, value);
                    next += 1;
                }
            }
        }
        let mut report = Report {
            schema: SCHEMA.into(),
            partitions: self.partitions(),
            bundles: vec![],
            endpoints: vec![],
            evaluations: vec![],
            metrics: None,
        };
        let mut predefined_queue = Vec::new();
        for fold in selected {
            let heldout = &self.partitions[fold];
            // Same shuffled training order as Python: interleave partitions again.
            let mut order: Vec<_> = (0..self.tasks.len()).collect();
            stable_shuffle(&mut order, self.config.shuffle_seed);
            let training: Vec<_> = order.into_iter().filter(|i| !heldout.contains(i)).collect();
            let mut bundle = Bundle {
                fold,
                round: 0,
                training_ids: if self.config.condition == Condition::Predefined {
                    vec![]
                } else {
                    training
                        .iter()
                        .map(|i| self.tasks[*i].public.id().to_owned())
                        .collect()
                },
                prompts: self.seed.clone(),
                skills: vec![],
            };
            if let Some(imported) = &self.imported_bundle {
                ensure!(
                    self.config.condition == Condition::Predefined,
                    "imported bundles are only valid for forward stages"
                );
                bundle.round = imported.round;
                bundle.prompts = imported.prompts.clone();
                bundle.skills = imported.skills.clone();
                bundle.training_ids = imported.training_ids.clone();
            }
            if self.config.condition != Condition::Direct {
                let rounds = if self.config.condition == Condition::Predefined {
                    0
                } else {
                    self.config.rounds
                };
                for round in 1..=rounds {
                    let mut round_records = Vec::new();
                    for phase in [Phase::Reconstruction, Phase::Library] {
                        if phase == Phase::Reconstruction
                            && self.config.condition == Condition::NoReconstruction
                        {
                            continue;
                        }
                        let name = format!("fold/{fold}/round/{round}/{phase:?}");
                        let binding = Binding {
                            identity: identity.clone(),
                            predecessor: serde_json::to_value(&bundle)?,
                        };
                        let artifact: PhaseArtifact = match load(store, &name, &binding).await? {
                            Some(v) => v,
                            None => {
                                ensure!(
                                    steps.contains(&Step::Train),
                                    "missing committed training predecessor {name}"
                                );
                                let v = self
                                    .train_phase(backend, &training, &bundle, round, phase)
                                    .await?;
                                save(store, &name, binding, &v).await?;
                                v
                            }
                        };
                        ensure!(
                            artifact.round == round
                                && artifact.phase == phase
                                && artifact.bundle.fold == fold
                                && artifact.bundle.round == round
                                && artifact.bundle.training_ids == bundle.training_ids,
                            "invalid committed training bundle"
                        );
                        ensure!(
                            artifact
                                .records
                                .iter()
                                .map(|r| &r.task_id)
                                .eq(bundle.training_ids.iter()),
                            "training denominator mismatch"
                        );
                        if self.config.paper_protocol {
                            round_records.extend(artifact.records.iter().cloned());
                        }
                        bundle = artifact.bundle;
                    }
                    if self.config.paper_protocol {
                        let scope = Scope {
                            config: &self.config,
                            fold,
                            round,
                        };
                        let name = format!("fold/{fold}/round/{round}/refined_bundle");
                        let binding = Binding {
                            identity: identity.clone(),
                            predecessor: serde_json::json!({"frozen_bundle":bundle,"round_records":round_records}),
                        };
                        let refined: Bundle = match load(store, &name, &binding).await? {
                            Some(saved) => saved,
                            None => {
                                ensure!(
                                    steps.contains(&Step::Train),
                                    "missing committed round refinement {name}"
                                );
                                let aggregate = backend
                                    .aggregate(scope, Phase::Library, &bundle, &round_records)
                                    .await?;
                                let mut updated = bundle.clone();
                                if self.config.condition != Condition::NoNlfpRefinement {
                                    updated.prompts = aggregate.prompts;
                                }
                                save(store, &name, binding, &updated).await?;
                                updated
                            }
                        };
                        ensure!(
                            refined.fold == fold
                                && refined.round == round
                                && refined.training_ids == bundle.training_ids,
                            "invalid committed round refinement bundle"
                        );
                        bundle = refined;
                    }
                }
                // A distinct final artifact pins the last round; there is NO best-round selector.
                let b = Binding {
                    identity: identity.clone(),
                    predecessor: serde_json::to_value(&bundle)?,
                };
                if let Some(saved) =
                    load::<Bundle, _>(store, &format!("fold/{fold}/final_bundle"), &b).await?
                {
                    ensure!(saved == bundle, "final bundle changed");
                } else {
                    save(store, &format!("fold/{fold}/final_bundle"), b, &bundle).await?;
                }
                report.bundles.push(bundle.clone());
            }
            if !steps.iter().any(|s| *s >= Step::Forward) {
                continue;
            }
            if self.config.condition == Condition::Predefined {
                // Each predefined fold has its own immutable bundle, but no
                // training dependency. Admit all held-out tasks into one pool.
                for (position, &index) in heldout.iter().enumerate() {
                    predefined_queue.push((
                        fold,
                        position,
                        index,
                        bundle.clone(),
                        training.clone(),
                    ));
                }
                continue;
            }
            let mut pending = futures_util::stream::FuturesUnordered::new();
            let mut next = 0;
            let mut results: Vec<Option<(Endpoint, Option<EvaluationRecord>)>> =
                (0..heldout.len()).map(|_| None).collect();
            while next < heldout.len() || !pending.is_empty() {
                while next < heldout.len() && pending.len() < self.task_concurrency {
                    let index = heldout[next];
                    pending.push(self.heldout_task(
                        backend,
                        evaluator,
                        store,
                        steps,
                        &identity,
                        fold,
                        next,
                        index,
                        &self.tasks[index],
                        &bundle,
                        &training,
                        &fixed,
                    ));
                    next += 1;
                }
                let (position, endpoint, evaluation) = pending
                    .next()
                    .await
                    .expect("pending held-out task set is non-empty")?;
                results[position] = Some((endpoint, evaluation));
            }
            for result in results {
                let (endpoint, evaluation) = result.expect("missing held-out task result");
                report.endpoints.push(endpoint);
                if let Some(record) = evaluation {
                    report.evaluations.push(record);
                }
            }
        }
        if !predefined_queue.is_empty() {
            let total = predefined_queue.len();
            let identity_ref = &identity;
            let fixed_ref = &fixed;
            let work = futures_util::stream::iter(predefined_queue.into_iter().enumerate().map(
                |(order, (fold, position, index, bundle, training))| async move {
                    let (_, endpoint, evaluation) = self
                        .heldout_task(
                            backend,
                            evaluator,
                            store,
                            steps,
                            identity_ref,
                            fold,
                            position,
                            index,
                            &self.tasks[index],
                            &bundle,
                            &training,
                            fixed_ref,
                        )
                        .await?;
                    Ok::<_, anyhow::Error>((order, endpoint, evaluation))
                },
            ))
            .buffer_unordered(self.task_concurrency);
            futures_util::pin_mut!(work);
            let mut ordered = vec![None; total];
            while let Some(result) = work.next().await {
                let (order, endpoint, evaluation) = result?;
                ordered[order] = Some((endpoint, evaluation));
            }
            for result in ordered {
                let (endpoint, evaluation) = result.expect("missing predefined held-out result");
                report.endpoints.push(endpoint);
                if let Some(record) = evaluation {
                    report.evaluations.push(record);
                }
            }
        }
        if steps.contains(&Step::Metrics) {
            let expected: usize = self
                .config
                .only_folds
                .clone()
                .unwrap_or_else(|| (0..self.config.folds).collect())
                .iter()
                .map(|f| self.partitions[*f].len())
                .sum();
            ensure!(
                report.endpoints.len() == expected && report.evaluations.len() == expected,
                "evaluation denominator mismatch"
            );
            let mut metrics = Metrics {
                endpoints: expected,
                generation_errors: report
                    .endpoints
                    .iter()
                    .filter(|r| r.error.is_some())
                    .count(),
                ..Metrics::default()
            };
            for record in &report.evaluations {
                metrics.alignment.add(&record.alignment);
                metrics.computable.add(&record.computable);
                metrics.proof.add(&record.proof);
                if self.config.paper_protocol {
                    for case in &record.case_evaluations {
                        metrics.computable_cases.add(&case.computable);
                        metrics.proof_cases.add(&case.proof);
                    }
                }
            }
            let b = Binding {
                identity,
                predecessor: serde_json::json!({"endpoints": report.endpoints, "evaluations": report.evaluations}),
            };
            if let Some(old) = load::<Metrics, _>(store, "metrics", &b).await? {
                ensure!(old == metrics, "metrics mismatch");
            } else {
                save(store, "metrics", b, &metrics).await?;
            }
            report.metrics = Some(metrics);
        }
        Ok(report)
    }

    async fn selected<B: Backend>(
        &self,
        _backend: &B,
        _scope: Scope<'_>,
        _task: &PublicTask,
        bundle: &Bundle,
    ) -> Result<Vec<Skill>> {
        // Each downstream model agent receives the available library and
        // selects relevant entries with ReAct tools in its own invocation.
        // No separate model request is spent on skill selection.
        Ok(bundle.skills.clone())
    }
    async fn train_task<B: Backend>(
        &self,
        backend: &B,
        scope: Scope<'_>,
        position: usize,
        index: usize,
        bundle: &Bundle,
        phase: Phase,
    ) -> (usize, TrainingRecord) {
        for attempt in 1..TASK_MAX_ATTEMPTS {
            let (record, retryable) = self
                .train_task_once(backend, scope, index, bundle, phase)
                .await;
            if !retryable {
                return (position, record);
            }
            task_retry_delay(attempt).await;
        }
        let (record, _) = self
            .train_task_once(backend, scope, index, bundle, phase)
            .await;
        (position, record)
    }

    async fn train_task_once<B: Backend>(
        &self,
        backend: &B,
        scope: Scope<'_>,
        index: usize,
        bundle: &Bundle,
        phase: Phase,
    ) -> (TrainingRecord, bool) {
        let task = &self.tasks[index];
        let mut record = TrainingRecord {
            task_id: task.public.id().into(),
            candidate: None,
            feedback: None,
            suggestion: None,
            error: None,
        };
        let result: Result<()> = async {
            let skills = match phase {
                Phase::Reconstruction => vec![],
                Phase::Library => self.selected(backend, scope, &task.public, bundle).await?,
            };
            let nlfp = match phase {
                Phase::Reconstruction => {
                    backend
                        .reconstruct(
                            scope,
                            ReconstructionInput {
                                task: &task.public,
                                reference_spec: task.reference.formal_spec(),
                                prompts: &bundle.prompts,
                            },
                        )
                        .await?
                }
                Phase::Library => {
                    backend
                        .encode(
                            scope,
                            GenerationInput {
                                task: &task.public,
                                prompts: &bundle.prompts,
                                skills: &skills,
                            },
                        )
                        .await?
                }
            };
            let spec = backend
                .decode_with_skills(
                    scope,
                    GenerationInput {
                        task: &task.public,
                        prompts: &bundle.prompts,
                        skills: &skills,
                    },
                    &nlfp,
                )
                .await?;
            let candidate = Candidate { nlfp, spec };
            record.candidate = Some(candidate.clone());
            let input = AlignmentInput {
                task: &task.public,
                reference_spec: task.reference.formal_spec(),
                reference_program: task.reference.canonical_python(),
                candidate: &candidate,
            };
            // These channels read the same immutable candidate; none consumes
            // another channel's output. Join without short-circuiting so every
            // channel keeps its own receipt/error before suggestion/aggregation.
            let computable_check = async {
                if self.config.condition == Condition::NoComputableFeedback {
                    return Ok(None);
                }
                let tests = match backend
                    .training_tests_with_canonical(
                        scope,
                        &task.public,
                        &candidate,
                        task.reference.canonical_python(),
                    )
                    .await
                {
                    Ok(tests) => tests,
                    Err(error) => {
                        let error = error.context("training test proposals");
                        if backend.retryable_task_error(&error) {
                            return Err(error);
                        }
                        return Ok(Some(infrastructure(error)));
                    }
                };
                Ok::<Option<Evidence>, anyhow::Error>(Some(evidence_or_retry(
                    backend,
                    backend
                        .computable_feedback(
                            scope,
                            &ComputableInput {
                                task: &task.public,
                                reference_spec: task.reference.formal_spec(),
                                candidate: &candidate,
                                tests: &tests,
                            },
                        )
                        .await,
                )?))
            };
            let canonical_check = async {
                match task.reference.canonical_python() {
                    Some(source) if self.config.condition != Condition::NoCanonicalFeedback => {
                        Ok::<Option<Evidence>, anyhow::Error>(Some(evidence_or_retry(
                            backend,
                            backend
                                .canonical_feedback(
                                    scope,
                                    &CanonicalInput {
                                        task: &task.public,
                                        candidate: &candidate,
                                        canonical_python: source,
                                    },
                                )
                                .await,
                        )?))
                    }
                    _ => Ok(None),
                }
            };
            let (computable, canonical, alignment, compilation) = futures_util::join!(
                computable_check,
                canonical_check,
                backend.alignment(scope, &input),
                backend.compile(scope, &task.public, &candidate),
            );
            let feedback = Feedback {
                alignment: evidence_or_retry(backend, alignment)?,
                compilation: evidence_or_retry(backend, compilation)?,
                computable: computable?,
                canonical: canonical?,
            };
            record.feedback = Some(feedback);
            Ok(())
        }
        .await;
        let mut retryable = false;
        if let Err(error) = result {
            retryable = backend.retryable_task_error(&error);
            record.error = Some(message(error));
        }
        (record, retryable)
    }

    async fn train_phase<B: Backend>(
        &self,
        backend: &B,
        training: &[usize],
        bundle: &Bundle,
        round: usize,
        phase: Phase,
    ) -> Result<PhaseArtifact> {
        let scope = Scope {
            config: &self.config,
            fold: bundle.fold,
            round,
        };
        let mut pending = futures_util::stream::FuturesUnordered::new();
        let mut next = 0;
        let mut records: Vec<Option<TrainingRecord>> = (0..training.len()).map(|_| None).collect();
        while next < training.len() || !pending.is_empty() {
            while next < training.len() && pending.len() < self.task_concurrency {
                let position = next;
                let index = training[position];
                pending.push(self.train_task(backend, scope, position, index, bundle, phase));
                next += 1;
            }
            let (position, record) = pending
                .next()
                .await
                .expect("pending training task set is non-empty");
            records[position] = Some(record);
        }
        let records: Vec<TrainingRecord> = records
            .into_iter()
            .map(|record| record.expect("missing completed training task"))
            .collect();
        // Operational aggregation errors stop this phase; its predecessor remains
        // committed. Individual failed tasks remain visible to the aggregator.
        let aggregate = if self.config.paper_protocol {
            Aggregate {
                prompts: bundle.prompts.clone(),
                skill_updates: vec![],
            }
        } else {
            backend.aggregate(scope, phase, bundle, &records).await?
        };
        let mut updated = bundle.clone();
        updated.round = round;
        if self.config.condition != Condition::NoNlfpRefinement {
            match phase {
                Phase::Reconstruction => {
                    updated.prompts.encoder = aggregate.prompts.encoder.clone();
                    updated.prompts.decoder = aggregate.prompts.decoder.clone();
                }
                Phase::Library => {
                    updated.prompts.generator = aggregate.prompts.generator.clone();
                    updated.prompts.decoder = aggregate.prompts.decoder.clone();
                }
            }
        }
        if phase == Phase::Library {
            let mut created = 0;
            let mut changed = 0;
            let mut seen = BTreeSet::new();
            for skill in &aggregate.skill_updates {
                ensure!(seen.insert(skill.id.as_str()), "duplicate skill update");
                ensure!(
                    skill.content.as_str().chars().count() <= self.config.budgets.skill_chars,
                    "skill exceeds configured content limit"
                );
                if let Some(existing) = updated.skills.iter_mut().find(|s| s.id == skill.id) {
                    if changed < self.config.budgets.updated_skills {
                        *existing = skill.clone();
                        changed += 1;
                    }
                } else if created < self.config.budgets.new_skills {
                    updated.skills.push(skill.clone());
                    created += 1;
                }
            }
        }
        Ok(PhaseArtifact {
            phase,
            round,
            records,
            aggregate,
            bundle: updated,
        })
    }

    #[allow(clippy::too_many_arguments)]
    async fn heldout_task<B: Backend, E: Evaluator, S: Store>(
        &self,
        backend: &B,
        evaluator: &E,
        store: &S,
        steps: &[Step],
        identity: &Value,
        fold: usize,
        position: usize,
        index: usize,
        task: &Task,
        bundle: &Bundle,
        training: &[usize],
        fixed: &BTreeMap<usize, FrozenInputs>,
    ) -> Result<(usize, Endpoint, Option<EvaluationRecord>)> {
        let examples: Vec<_> = if self.config.condition == Condition::Direct {
            training
                .iter()
                .take(self.config.few_shot_count)
                .copied()
                .collect()
        } else {
            vec![]
        };
        let binding = Binding {
            identity: identity.clone(),
            predecessor: serde_json::json!({"bundle": bundle, "task": task.public, "example_ids": examples.iter().map(|i| self.tasks[*i].public.id()).collect::<Vec<_>>() }),
        };
        let name = format!("fold/{fold}/endpoint/{index}");
        let endpoint: Endpoint = match load(store, &name, &binding).await? {
            Some(v) => v,
            None => {
                ensure!(
                    steps.contains(&Step::Forward),
                    "missing committed endpoint {name}"
                );
                let v = self.forward(backend, task, bundle, &examples).await;
                save(store, &name, binding, &v).await?;
                v
            }
        };
        ensure!(
            endpoint.task_id == task.public.id() && endpoint.fold == fold,
            "endpoint identity mismatch"
        );
        if !steps.iter().any(|s| *s >= Step::Evaluate) {
            return Ok((position, endpoint, None));
        }

        let frozen = &fixed[&index];
        let binding = Binding {
            identity: identity.clone(),
            predecessor: serde_json::json!({"endpoint": endpoint, "fixed": frozen}),
        };
        let name = format!("fold/{fold}/evaluation/{index}");
        let record: EvaluationRecord = match load(store, &name, &binding).await? {
            Some(v) => v,
            None => {
                ensure!(
                    steps.contains(&Step::Evaluate),
                    "missing committed evaluation {name}"
                );
                let v = self
                    .evaluate(evaluator, task, bundle, &endpoint, frozen)
                    .await;
                save(store, &name, binding, &v).await?;
                v
            }
        };
        ensure!(
            record.task_id == task.public.id() && record.fold == fold,
            "evaluation identity mismatch"
        );
        Ok((position, endpoint, Some(record)))
    }

    async fn forward<B: Backend>(
        &self,
        backend: &B,
        task: &Task,
        bundle: &Bundle,
        examples: &[usize],
    ) -> Endpoint {
        for attempt in 1..TASK_MAX_ATTEMPTS {
            let (endpoint, retryable) = self.forward_once(backend, task, bundle, examples).await;
            if !retryable {
                return endpoint;
            }
            task_retry_delay(attempt).await;
        }
        self.forward_once(backend, task, bundle, examples).await.0
    }

    async fn forward_once<B: Backend>(
        &self,
        backend: &B,
        task: &Task,
        bundle: &Bundle,
        examples: &[usize],
    ) -> (Endpoint, bool) {
        let scope = Scope {
            config: &self.config,
            fold: bundle.fold,
            round: bundle.round,
        };
        let mut endpoint = Endpoint {
            task_id: task.public.id().into(),
            fold: bundle.fold,
            training_round: if matches!(
                self.config.condition,
                Condition::Direct | Condition::Predefined
            ) {
                None
            } else {
                Some(bundle.round)
            },
            example_ids: examples
                .iter()
                .map(|i| self.tasks[*i].public.id().into())
                .collect(),
            nlfp: None,
            spec: None,
            error: None,
            repair_feedback: vec![],
        };
        let result: Result<()> = async {
            if self.config.condition == Condition::Direct {
                endpoint.spec = Some(
                    backend
                        .direct(
                            scope,
                            DirectInput {
                                task: &task.public,
                                chain_of_thought: true,
                                examples: examples
                                    .iter()
                                    .map(|i| DirectExample {
                                        task: &self.tasks[*i].public,
                                        spec: self.tasks[*i].reference.formal_spec(),
                                    })
                                    .collect(),
                            },
                        )
                        .await?,
                );
                return Ok(());
            }
            let skills = self.selected(backend, scope, &task.public, bundle).await?;
            let nlfp = backend
                .encode(
                    scope,
                    GenerationInput {
                        task: &task.public,
                        prompts: &bundle.prompts,
                        skills: &skills,
                    },
                )
                .await?;
            endpoint.nlfp = Some(nlfp.clone());
            let spec = backend
                .decode_with_skills(
                    scope,
                    GenerationInput {
                        task: &task.public,
                        prompts: &bundle.prompts,
                        skills: &skills,
                    },
                    &nlfp,
                )
                .await?;
            let mut candidate = Candidate { nlfp, spec };
            endpoint.spec = Some(candidate.spec.clone());
            // Compilation and freshly generated public tests are the only repair
            // oracles. Fixed evaluation inputs remain in evaluator capability.
            for attempt in 0..=self.config.budgets.compile_repairs {
                let compilation = backend
                    .compile(scope, &task.public, &candidate)
                    .await;
                let compilation = evidence_or_retry(backend, compilation)?;
                let passed = matches!(compilation, Evidence::Pass { .. });
                let feedback = Feedback {
                    compilation,
                    alignment: Evidence::NotAttempted {
                        reason: NonEmpty::new("independent alignment excluded from repair")?,
                    },
                    computable: None,
                    canonical: None,
                };
                endpoint.repair_feedback.push(feedback.clone());
                if passed {
                    break;
                }
                if !matches!(feedback.compilation, Evidence::Fail { .. })
                    || attempt == self.config.budgets.compile_repairs
                {
                    // Retain the exact failed/unresolved candidate and receipts
                    // for evaluation/accounting, but never imply readiness from
                    // `spec.is_some()` plus a null endpoint error.
                    let readiness = if matches!(feedback.compilation, Evidence::Fail { .. }) {
                        "rejected"
                    } else {
                        "unresolved"
                    };
                    bail!("candidate compilation {readiness}; bounded repair finished without confirmed readiness; exact source and feedback retained");
                }
                candidate = backend
                    .repair(
                        scope,
                        GenerationInput {
                            task: &task.public,
                            prompts: &bundle.prompts,
                            skills: &skills,
                        },
                        &candidate,
                        &feedback,
                    )
                    .await?;
                endpoint.nlfp = Some(candidate.nlfp.clone());
                endpoint.spec = Some(candidate.spec.clone());
            }
            if self.config.condition != Condition::NoComputableFeedback
                && self.config.budgets.testcase_repairs > 0
            {
                let tests = backend
                    .training_tests(scope, &task.public, &candidate)
                    .await?;
                for attempt in 0..=self.config.budgets.testcase_repairs {
                    let evidence = backend
                        .public_test_feedback(scope, &task.public, &candidate, &tests)
                        .await;
                    let evidence = evidence_or_retry(backend, evidence)?;
                    // Search failure / UNKNOWN cannot trigger counterexample repair.
                    let failed = matches!(evidence, Evidence::Fail { .. });
                    let feedback = Feedback {
                        alignment: Evidence::NotAttempted {
                            reason: NonEmpty::new("independent alignment excluded from repair")?,
                        },
                        compilation: Evidence::NotAttempted {
                            reason: NonEmpty::new("test repair feedback")?,
                        },
                        computable: Some(evidence),
                        canonical: None,
                    };
                    endpoint.repair_feedback.push(feedback.clone());
                    if !failed || attempt == self.config.budgets.testcase_repairs {
                        break;
                    }
                    candidate = backend
                        .repair(
                            scope,
                            GenerationInput {
                                task: &task.public,
                                prompts: &bundle.prompts,
                                skills: &skills,
                            },
                            &candidate,
                            &feedback,
                        )
                        .await?;
                    endpoint.nlfp = Some(candidate.nlfp.clone());
                    endpoint.spec = Some(candidate.spec.clone());
                    // Every repaired candidate is checked; compilation is distinct
                    // evidence and does not establish NL alignment or test success.
                    let compilation = backend
                        .compile(scope, &task.public, &candidate)
                        .await;
                    let compilation = evidence_or_retry(backend, compilation)?;
                    let passed = matches!(compilation, Evidence::Pass { .. });
                    endpoint.repair_feedback.push(Feedback {
                        alignment: Evidence::NotAttempted {
                            reason: NonEmpty::new("independent alignment excluded from repair")?,
                        },
                        compilation,
                        computable: None,
                        canonical: None,
                    });
                    if !passed {
                        let readiness = if matches!(endpoint.repair_feedback.last().expect("compilation feedback").compilation, Evidence::Fail { .. }) {
                            "rejected"
                        } else {
                            "unresolved"
                        };
                        bail!("test-repaired candidate compilation {readiness}; exact source and feedback retained");
                    }
                }
            }
            Ok(())
        }
        .await;
        let mut retryable = false;
        if let Err(error) = result {
            retryable = backend.retryable_task_error(&error);
            endpoint.error = Some(message(error));
        }
        (endpoint, retryable)
    }

    async fn evaluate<E: Evaluator>(
        &self,
        evaluator: &E,
        task: &Task,
        bundle: &Bundle,
        endpoint: &Endpoint,
        frozen: &FrozenInputs,
    ) -> EvaluationRecord {
        // Endpoint persistence precedes entry here. Evaluation channels are
        // independent and private; join_all drains all three and preserves
        // Channel::ALL order even when completion/error order differs.
        let results =
            futures_util::future::join_all(Channel::ALL.into_iter().map(|channel| async move {
                match &endpoint.spec {
                    None => Evidence::Missing {
                        reason: NonEmpty::new(
                            "generation produced no candidate; retained in denominator",
                        )
                        .expect("literal"),
                    },
                    Some(candidate) => {
                        let fixed = match frozen {
                            FrozenInputs::Ready { inputs } => Some(inputs),
                            _ => None,
                        };
                        if fixed.is_none() && channel != Channel::Alignment {
                            Evidence::Unknown {
                                reason: NonEmpty::new("fixed evaluation inputs unavailable")
                                    .expect("literal"),
                            }
                        } else if channel != Channel::Alignment && fixed.is_some_and(|inputs|
                            inputs.cases.iter().any(|case| !matches!(&case.validation,Evidence::Pass{..}))) {
                            Evidence::Unknown { reason: NonEmpty::new(
                                "fixed task contains type-invalid or unvalidated cases; retained in denominator"
                            ).expect("literal") }
                        } else {
                            self.evaluate_channel_retry(
                                    evaluator,
                                    Scope {
                                        config: &self.config,
                                        fold: bundle.fold,
                                        round: bundle.round,
                                    },
                                    channel,
                                    EvaluationInput {
                                        task: &task.public,
                                        reference: &task.reference,
                                        candidate,
                                        fixed,
                                    },
                                )
                                .await
                        }
                    }
                }
            }))
            .await;
        let case_evaluations = if self.config.paper_protocol {
            match (&endpoint.spec, frozen) {
                (Some(candidate), FrozenInputs::Ready { inputs }) => {
                    futures_util::future::join_all(inputs.cases.iter().map(|validated| async {
                        if !matches!(&validated.validation, Evidence::Pass { .. }) {
                            let reason = NonEmpty::new(format!(
                                "fixed case {} has no validated typed value: {:?}",
                                validated.case.id.as_str(),
                                validated.validation
                            ))
                            .expect("diagnostic is nonempty");
                            return CaseEvaluation {
                                case_id: validated.case.id.as_str().to_owned(),
                                positive: validated.case.positive,
                                computable: Evidence::Unknown {
                                    reason: reason.clone(),
                                },
                                proof: Evidence::Unknown { reason },
                            };
                        }
                        let single = FixedInputs {
                            cases: vec![validated.clone()],
                        };
                        let computable = self
                            .evaluate_channel_retry(
                                evaluator,
                                Scope {
                                    config: &self.config,
                                    fold: bundle.fold,
                                    round: bundle.round,
                                },
                                Channel::Computable,
                                EvaluationInput {
                                    task: &task.public,
                                    reference: &task.reference,
                                    candidate,
                                    fixed: Some(&single),
                                },
                            )
                            .await;
                        let proof = self
                            .evaluate_channel_retry(
                                evaluator,
                                Scope {
                                    config: &self.config,
                                    fold: bundle.fold,
                                    round: bundle.round,
                                },
                                Channel::Proof,
                                EvaluationInput {
                                    task: &task.public,
                                    reference: &task.reference,
                                    candidate,
                                    fixed: Some(&single),
                                },
                            )
                            .await;
                        CaseEvaluation {
                            case_id: validated.case.id.as_str().to_owned(),
                            positive: validated.case.positive,
                            computable,
                            proof,
                        }
                    }))
                    .await
                }
                _ => Vec::new(),
            }
        } else {
            Vec::new()
        };
        let mut values = results.into_iter();
        EvaluationRecord {
            task_id: task.public.id().into(),
            fold: bundle.fold,
            alignment: values.next().expect("three channels"),
            computable: values.next().expect("three channels"),
            proof: values.next().expect("three channels"),
            case_evaluations,
        }
    }

    async fn evaluate_channel_retry<E: Evaluator>(
        &self,
        evaluator: &E,
        scope: Scope<'_>,
        channel: Channel,
        input: EvaluationInput<'_>,
    ) -> Evidence {
        for attempt in 1..=TASK_MAX_ATTEMPTS {
            match evaluator.evaluate(scope, channel, input).await {
                Ok(evidence) => return evidence,
                Err(error) => {
                    if attempt == TASK_MAX_ATTEMPTS || !evaluator.retryable_task_error(&error) {
                        return infrastructure(error);
                    }
                    task_retry_delay(attempt).await;
                }
            }
        }
        unreachable!("task retry loop executes at least once")
    }
}

async fn load<T: DeserializeOwned, S: Store>(
    store: &S,
    name: &str,
    binding: &Binding,
) -> Result<Option<T>> {
    match store.load(name).await? {
        None => Ok(None),
        Some(value) => {
            ensure!(
                &value.binding == binding,
                "checkpoint binding mismatch: {name}"
            );
            Ok(Some(
                serde_json::from_value(value.payload)
                    .with_context(|| format!("invalid artifact {name}"))?,
            ))
        }
    }
}
async fn save<T: Serialize, S: Store>(
    store: &S,
    name: &str,
    binding: Binding,
    payload: &T,
) -> Result<()> {
    store
        .commit(
            name,
            &StoredArtifact {
                binding,
                payload: serde_json::to_value(payload)?,
            },
        )
        .await
}

/// Python-compatible SplitMix64 + unbiased Fisher–Yates, preserving input order.
pub fn stable_shuffle<T>(values: &mut [T], mut state: u64) {
    for i in (1..values.len()).rev() {
        let bound = (i + 1) as u128;
        let limit = (1_u128 << 64) - ((1_u128 << 64) % bound);
        let j = loop {
            state = state.wrapping_add(0x9E3779B97F4A7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
            z ^= z >> 31;
            if (z as u128) < limit {
                break (z as u128 % bound) as usize;
            }
        };
        values.swap(i, j);
    }
}
