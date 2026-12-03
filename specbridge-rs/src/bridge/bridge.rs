use super::common::{Check, Point, Runtime};
use crate::method::{
    domain::{NonEmpty, PublicTask},
    workflow::*,
};
use crate::runtime::llm::ValidationFeedback;
use anyhow::{Context, Result, ensure};
use futures_util::{StreamExt, stream};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
#[cfg(test)]
#[path = "bridge_grounding_tests.rs"]
mod grounding_tests;
#[path = "bridge_readiness.rs"]
mod readiness;
#[cfg(test)]
#[path = "bridge_review_tests.rs"]
mod review_tests;
#[cfg(test)]
#[path = "bridge_role_tests.rs"]
mod role_tests;
#[cfg(test)]
#[path = "bridge_targeted_admission_live_tests.rs"]
mod targeted_admission_live_tests;
#[cfg(test)]
#[path = "bridge_targeted_live_tests.rs"]
mod targeted_live_tests;
#[cfg(test)]
#[path = "bridge_tests.rs"]
mod tests;
#[path = "bridge_witness.rs"]
mod witness;
#[cfg(test)]
#[path = "bridge_witness_tests.rs"]
mod witness_tests;
use witness::*;
#[path = "bridge_learning.rs"]
mod learning;
use learning::*;

pub const REVISION: &str = "rust-native-bridge/paper-agent-boundaries-v45";
// Learning changes the adapter identity, not the public-source audit protocol.
const AUDIT_REVISION: &str = "rust-native-bridge/public-clause-audit-v29";

const REVIEW_SCHEMA: &str = r#"{"status":"pass|violation|unknown","findings":[{"kind":"concrete_public_violation|vacuous_tautology|output_role_reversal|unsupported_added_constraint|unconnected_witness","evidence_mode":"concrete_behavior|structural_omission","witness":{"point":{"arguments":["restricted JSON literals matching signature"],"output":"restricted JSON literal"},"claimed_predicate_truth":false},"public_basis":"exact public wording","source_evidence":"specific source fragment","explanation":"bounded public-only explanation","repair_grounding":{"status":"determined|missing|unresolved","public_basis":"exact public quote authorizing the delta or exposing the gap","semantic_delta":"specific proposed change or missing relation","rationale":"public-only model judgment of why this delta is determined, missing, or unresolved"}}],"correction":"one bounded correction instruction or null","uncertainty":"reason public evidence is insufficient, or null"}"#;
const MAX_REVIEW_FINDINGS: usize = 8;
const MAX_REVIEW_TEXT: usize = 8192;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum SemanticReviewStatus {
    Pass,
    Violation,
    Unknown,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum SemanticFindingKind {
    ConcretePublicViolation,
    VacuousTautology,
    OutputRoleReversal,
    UnsupportedAddedConstraint,
    UnconnectedWitness,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct SemanticFinding {
    kind: SemanticFindingKind,
    public_basis: String,
    source_evidence: String,
    explanation: String,
    #[serde(default)]
    repair_grounding: Option<RepairGrounding>,
    #[serde(default)]
    evidence_mode: Option<EvidenceMode>,
    #[serde(default)]
    witness: Option<BehaviorWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    machine_witness: Option<WitnessEvidence>,
}
/// Public model judgment only. Citation binding checks provenance, not entailment.
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum RepairGroundingStatus {
    Determined,
    Missing,
    Unresolved,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct RepairGrounding {
    status: RepairGroundingStatus,
    public_basis: String,
    semantic_delta: String,
    rationale: String,
}
impl RepairGrounding {
    fn bounded(&self) -> bool {
        [&self.public_basis, &self.semantic_delta, &self.rationale]
            .iter()
            .all(|s| !s.trim().is_empty() && s.len() <= MAX_REVIEW_TEXT)
    }
}
#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum RepairRoute {
    CorrectBounded,
    NeedsPublicClarification,
    Unknown,
    NotApplicable,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct SemanticReview {
    status: SemanticReviewStatus,
    findings: Vec<SemanticFinding>,
    correction: Option<String>,
    uncertainty: Option<String>,
}
impl SemanticReview {
    fn validate_context(&self, data: &Value) -> Result<()> {
        self.validate()?;
        let support = &data["permitted_public_support"];
        let task: PublicTask = serde_json::from_value(data["public_task"].clone())?;
        let source = data["candidate_source"]
            .as_str()
            .context("missing reviewer source")?;
        let code = without_lean_comments(source)?;
        for finding in &self.findings {
            ensure!(
                public_prose_excerpt_matches(task.natural_language(), &finding.public_basis)
                    || task.signature().contains(&finding.public_basis)
                    || public_support_contains(support, &finding.public_basis),
                "review finding lacks exact public basis"
            );
            if let Some(grounding) = &finding.repair_grounding {
                ensure!(
                    grounding.bounded()
                        && (public_prose_excerpt_matches(
                            task.natural_language(),
                            &grounding.public_basis,
                        ) || task.signature().contains(&grounding.public_basis)
                            || public_support_contains(support, &grounding.public_basis)),
                    "repair grounding lacks bounded delta/rationale or exact public citation"
                );
            }
            ensure!(
                source_excerpt_matches(source, &code, &finding.source_evidence),
                "review finding lacks non-comment source evidence"
            );
        }
        Ok(())
    }
    fn correction_instruction(&self) -> &str {
        PUBLIC_FINDINGS_CORRECTION_INSTRUCTION
    }
    fn validate(&self) -> Result<()> {
        ensure!(
            self.findings.len() <= MAX_REVIEW_FINDINGS,
            "semantic review has too many findings"
        );
        for finding in &self.findings {
            for text in [
                &finding.public_basis,
                &finding.source_evidence,
                &finding.explanation,
            ] {
                ensure!(
                    !text.trim().is_empty() && text.len() <= MAX_REVIEW_TEXT,
                    "semantic review text is empty or unbounded"
                );
            }
        }
        ensure!(
            self.status != SemanticReviewStatus::Violation || !self.findings.is_empty(),
            "violation review must identify a concrete public finding"
        );
        ensure!(
            self.status != SemanticReviewStatus::Pass || self.findings.is_empty(),
            "pass cannot contain violations"
        );
        ensure!(
            self.status == SemanticReviewStatus::Violation || self.correction.is_none(),
            "only violation can request correction"
        );
        // Correction availability is independent of a usable semantic finding.
        // Missing/null/blank instructions do not spend format-recovery attempts.
        if self.status == SemanticReviewStatus::Unknown {
            ensure!(
                self.uncertainty
                    .as_ref()
                    .is_some_and(|text| !text.trim().is_empty() && text.len() <= MAX_REVIEW_TEXT),
                "unknown review must explain its uncertainty"
            );
        } else {
            ensure!(
                self.uncertainty.is_none(),
                "uncertainty must be recorded as unknown"
            );
        }
        if let Some(correction) = &self.correction {
            ensure!(
                correction.len() <= MAX_REVIEW_TEXT,
                "semantic correction is unbounded"
            );
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum ReviewCorrectionStatus {
    NotApplicable,
    ContextUnbound,
    NoVerifiedBehaviorAuthority,
    MissingCorrection,
    Available,
}

/// Keep the bounded parsed response intact, even when its evidence cannot bind.
#[derive(Clone, Debug)]
struct ReviewedSemantic {
    review: SemanticReview,
    effective_status: SemanticReviewStatus,
    validation_error: Option<String>,
    correction_status: ReviewCorrectionStatus,
    repair_route: RepairRoute,
}
impl ReviewedSemantic {
    fn bind(review: SemanticReview, data: &Value) -> Self {
        let validation_error = review
            .validate_context(data)
            .err()
            .map(|e| format!("{e:#}"));
        let actionable = actionable_review(&review);
        let effective_status = if validation_error.is_some()
            || (review.status == SemanticReviewStatus::Violation && actionable.findings.is_empty())
        {
            SemanticReviewStatus::Unknown
        } else {
            review.status
        };
        let correction_status = if validation_error.is_some() {
            ReviewCorrectionStatus::ContextUnbound
        } else if effective_status == SemanticReviewStatus::Unknown {
            ReviewCorrectionStatus::NoVerifiedBehaviorAuthority
        } else if review.status != SemanticReviewStatus::Violation {
            ReviewCorrectionStatus::NotApplicable
        } else if review
            .correction
            .as_ref()
            .is_some_and(|s| !s.trim().is_empty())
        {
            ReviewCorrectionStatus::Available
        } else {
            ReviewCorrectionStatus::MissingCorrection
        };
        let repair_route = if validation_error.is_some() {
            RepairRoute::Unknown
        } else if review.status == SemanticReviewStatus::Violation
            && !actionable.findings.is_empty()
        {
            RepairRoute::CorrectBounded
        } else if review.findings.iter().any(|f| {
            valid_mode(f)
                && f.repair_grounding
                    .as_ref()
                    .is_some_and(|g| g.status == RepairGroundingStatus::Missing && g.bounded())
        }) {
            RepairRoute::NeedsPublicClarification
        } else if review.status == SemanticReviewStatus::Pass {
            RepairRoute::NotApplicable
        } else {
            RepairRoute::Unknown
        };
        Self {
            review,
            effective_status,
            validation_error,
            correction_status,
            repair_route,
        }
    }
}

// The request future uses only core validation in its format-recovery loop.
// Context binding happens once after that future settles; it never retries it.
async fn finish_semantic_review<F>(data: &Value, request: F) -> Result<ReviewedSemantic>
where
    F: std::future::Future<Output = Result<SemanticReview>>,
{
    Ok(ReviewedSemantic::bind(request.await?, data))
}

fn semantic_review_receipt_fields(observation: Option<&ReviewedSemantic>) -> Value {
    let original_model_review = observation.map(|r| {
        let mut original = r.review.clone();
        for finding in &mut original.findings {
            finding.machine_witness = None;
        }
        original
    });
    json!({
        "original_review": original_model_review,
        "original_model_review": original_model_review,
        "repair_route": observation.map_or(RepairRoute::Unknown, |r| r.repair_route),
        "repair_grounding_scope": "public_model_judgment_only; exact citations validate provenance, not semantic truth; structural findings are not machine proofs",
        "retained_diagnostics": observation.map(|r| r.review.findings.iter().filter(|f| !actionable_finding(f)).collect::<Vec<_>>()),
        "machine_witnesses": observation.map(|r| r.review.findings.iter().map(|f| &f.machine_witness).collect::<Vec<_>>()),
        "status": observation.map_or(SemanticReviewStatus::Unknown, |r| r.effective_status),
        "effective_status": observation.map_or(SemanticReviewStatus::Unknown, |r| r.effective_status),
        "original_status": observation.map(|r| r.review.status),
        "review": observation.map(|r| &r.review),
        "validation_error": observation.and_then(|r| r.validation_error.as_deref()),
        "correction_status": observation.map(|r| r.correction_status),
        "actionable_findings": observation.map(|r| if r.repair_route == RepairRoute::CorrectBounded { actionable_review(&r.review).findings } else { Vec::new() }),
        "method_budget": {"witness_checks_per_review_global": MAX_WITNESS_CHECKS_PER_REVIEW, "model_proof": false, "additional_model_calls": 0},
    })
}

/// Presentation-only whitespace tolerance for unquoted public prose. Never
/// normalize code/support or text that may specify literal output formatting.
fn public_prose_excerpt_matches(public: &str, excerpt: &str) -> bool {
    if excerpt.trim().is_empty() {
        return false;
    }
    if public.contains(excerpt) {
        return true;
    }
    if excerpt.chars().any(|c| matches!(c, '\"' | '\'' | '`')) {
        return false;
    }
    let quoted = excerpt.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut segment = String::new();
    let mut delimiter = None;
    for ch in public.chars().chain(std::iter::once('\0')) {
        if let Some(open) = delimiter {
            if ch == open {
                delimiter = None;
            }
            continue;
        }
        if matches!(ch, '\"' | '\'' | '`' | '\0') {
            let normalized = segment.split_whitespace().collect::<Vec<_>>().join(" ");
            if normalized.contains(&quoted) {
                return true;
            }
            segment.clear();
            if ch != '\0' {
                delimiter = Some(ch);
            }
        } else {
            segment.push(ch);
        }
    }
    false
}

fn public_support_contains(value: &Value, excerpt: &str) -> bool {
    match value {
        Value::String(text) => text.contains(excerpt),
        Value::Array(items) => items
            .iter()
            .any(|item| public_support_contains(item, excerpt)),
        Value::Object(items) => items
            .values()
            .any(|item| public_support_contains(item, excerpt)),
        _ => false,
    }
}
/// Machine-owned artifact role, independent of advisory NLFP and model findings.
fn specification_artifact_contract(task: &PublicTask) -> Value {
    json!({
        "expected_declaration": "problem_spec",
        "artifact_kind": "specification_predicate",
        "result_sort": "Prop",
        "implementation_role": "arbitrary_supplied_parameter",
        "quantification": "for_every_supplied_implementation",
        "public_signature": task.signature(),
        "public_signature_role": "type_of_function_being_specified",
        "requires_top_level_implementation": false,
        "input_scope": "supplied_arguments_unless_public_cross_input_obligation",
        "output_obligation_review": ["connected_output", "required_boolean_directions", "nonvacuous_public_domain"]
    })
}

fn semantic_review_data(task: &PublicTask, nlfp: &NonEmpty, source: &str, support: Value) -> Value {
    json!({"public_task":task,"nlfp":nlfp,"candidate_source":source,"permitted_public_support":support,
        "artifact_contract":specification_artifact_contract(task),
        "method_budget":{"witness_checks_per_review_global":MAX_WITNESS_CHECKS_PER_REVIEW,"model_proof":false,"additional_model_calls":0}})
}

/// Build the correction payload here so review and correction use the same
/// machine-owned contract even when model instructions demand a wrong artifact.
fn public_semantic_correction_data(
    task: &PublicTask,
    source_sha256: &str,
    source: &str,
    review: &SemanticReview,
    instruction: &str,
) -> Value {
    json!({"previous_source_sha256":source_sha256,"previous_source":source,
        "review":review,"instruction":instruction,
        "artifact_contract":specification_artifact_contract(task),
        "authority":"only retained determined repair deltas; public model judgment, not machine semantic proof; NLFP and prior ledger advisory"})
}

fn public_review_support(repository: &std::path::Path, support: &[String]) -> Result<Value> {
    let mut context = reference_context(repository, support, "")?;
    context
        .as_object_mut()
        .context("support context object")?
        .remove("reference_specification");
    Ok(context)
}

const FEEDBACK_CASE_CONCURRENCY: usize = 8;
const REVIEW_OPERATION: &str = "independently review candidate against public requirements only";
// This instruction supplies no task-specific mapping: the bound findings remain
// the authority, and the original optional reviewer instruction stays intact.
const PUBLIC_FINDINGS_CORRECTION_INSTRUCTION: &str = "Apply only the retained findings' independently determined repair_grounding.semantic_delta using their cited public rationale. Preserve other obligations and unresolved interpretations. A vacuity diagnosis alone supplies no missing grammar or mapping; never invent one. Public grounding remains a fallible model judgment, not machine semantic proof.";
const REVIEW_CORRECTION_OPERATION: &str = "correct the concrete public violation while preserving artifact_contract: emit the full problem_spec predicate over an arbitrary supplied implementation, retaining its binder; the public signature gives that parameter's type, not an instruction to emit a program; NLFP is advisory and may be wrong; do not preserve erroneous semantic ledger";
const SEMANTIC_REVIEW_SCHEMA: &str = "rust-native-public-semantic-review/v4";

/// Public-only representation review aid. It reports triggers and boundary
/// examples; it never certifies semantic equivalence.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum RepresentationReviewStatus {
    NotTriggered,
    ReviewRequired,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
struct RepresentationReview {
    status: RepresentationReviewStatus,
    triggers: Vec<String>,
    boundary_cases: Vec<String>,
    limitation: String,
}

fn representation_review(public: &str, nlfp: &str, source: &str) -> RepresentationReview {
    let text = format!("{public}\n{nlfp}").to_ascii_lowercase();
    let mut triggers = Vec::new();
    for (needle, label) in [
        ("coefficient", "coefficient positions"),
        ("derivative", "index shift and base case"),
        ("index", "index base and bounds"),
        ("recursive", "recursive base case"),
        ("prefix", "empty and singleton prefix"),
        ("maximum", "extremal witness and tie boundary"),
        ("guard", "input assurance versus output scope"),
        ("assume", "input assurance versus output scope"),
        ("nonempty", "input assurance versus output scope"),
    ] {
        if text.contains(needle) && !triggers.iter().any(|item| item == label) {
            triggers.push(label.to_owned());
        }
    }
    let boundary_cases = if triggers.iter().any(|item| item.contains("coefficient"))
        || triggers.iter().any(|item| item.contains("index shift"))
    {
        vec![
            "constant/singleton input".into(),
            "one-step input".into(),
            "two-step input".into(),
        ]
    } else if triggers.iter().any(|item| item.contains("base case"))
        || triggers.iter().any(|item| item.contains("prefix"))
    {
        vec![
            "empty input".into(),
            "singleton input".into(),
            "nearest boundary".into(),
        ]
    } else if !triggers.is_empty() {
        vec![
            "nearest boundary".into(),
            "inside and outside stated domain".into(),
        ]
    } else {
        Vec::new()
    };
    RepresentationReview {
        status: if triggers.is_empty() {
            RepresentationReviewStatus::NotTriggered
        } else {
            RepresentationReviewStatus::ReviewRequired
        },
        triggers,
        boundary_cases,
        limitation: format!(
            "heuristic public-text/source review only; compilation and examples do not prove semantic equivalence (source bytes: {})",
            source.len()
        ),
    }
}

/// Conservative lesson identity: presentation punctuation and case do not
/// create a second skill. This is deduplication, not semantic equivalence.
fn guidance_key(text: &str) -> String {
    text.chars()
        .map(|c| {
            if c.is_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                ' '
            }
        })
        .collect::<String>()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// Names from reviewed public support only; no task/reference definitions or
/// guessed APIs are added to candidate context.
fn public_support_inventory(repository: &std::path::Path, support: &[String]) -> Result<Value> {
    let context = reference_context(repository, support, "")?;
    let mut declarations = BTreeSet::new();
    for module in context["reviewed_module_sources"]
        .as_array()
        .into_iter()
        .flatten()
    {
        if let Some(source) = module["source"].as_str() {
            for line in source.lines() {
                let trimmed = line.trim_start();
                for keyword in [
                    "def ",
                    "theorem ",
                    "lemma ",
                    "inductive ",
                    "structure ",
                    "abbrev ",
                ] {
                    if let Some(rest) = trimmed.strip_prefix(keyword) {
                        if let Some(name) = rest.split_whitespace().next() {
                            declarations.insert(
                                name.trim_matches(|c: char| !c.is_alphanumeric() && c != '_')
                                    .to_owned(),
                            );
                        }
                    }
                }
            }
        }
    }
    Ok(
        json!({"source":"reviewed public support only", "declarations":declarations,
        "unresolved_imports":context["unresolved_imports"]}),
    )
}

/// Buffer at most eight cases and collect in input order. Cancellation drops
/// every in-flight check without detached tasks. Errors remain values so all
/// cases drain before return. Runtime alone admits physical LLM/Lean work.
async fn feedback_cases<T, F, Fut>(count: usize, check: F) -> Vec<Result<T>>
where
    F: Fn(usize) -> Fut,
    Fut: std::future::Future<Output = Result<T>>,
{
    stream::iter(0..count)
        .map(check)
        .buffered(FEEDBACK_CASE_CONCURRENCY)
        .collect()
        .await
}

enum FeedbackCase {
    Checked(Value),
    Unresolved(Value),
    Disagreement(Value),
}

/// Trusted, type-only declaration check. The public signature supplies the
/// implementation type; Lean elaboration/unification, not textual arity, checks
/// the candidate's complete adapter interface. This temporary axiom is never
/// used in a proof or appended to the candidate persisted for evaluation.
pub(super) fn declaration_check(signature: &str) -> Result<String> {
    Runtime::safe_source(signature)?;
    let signature = signature.trim();
    // A declaration modifier is not part of the implementation's type. This
    // is a type-only view; keep the persisted public signature/predicate intact.
    let signature = match signature.strip_prefix("noncomputable") {
        Some(rest) if rest.starts_with(char::is_whitespace) => rest.trim_start(),
        _ => signature,
    };
    let after_def = signature
        .strip_prefix("def")
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .context("native public signature must declare implementation")?
        .trim_start();
    let header = after_def
        .strip_prefix("implementation")
        .filter(|rest| {
            rest.chars()
                .next()
                .is_some_and(|c| c.is_whitespace() || "([{ :".contains(c))
        })
        .context("native public signature must declare exact implementation name and type")?;
    Ok(format!(
        r#"
namespace NlspecAdapterShape
axiom implementation {header}
end NlspecAdapterShape
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let implementationType := (← getConstInfo `NlspecAdapterShape.implementation).type
  let candidateType := (← getConstInfo `problem_spec).type
  forallTelescopeReducing implementationType fun arguments _ => do
    let pointType ← mkForallFVars arguments (mkSort Level.zero)
    let requiredType ← mkArrow implementationType pointType
    unless ← isDefEq candidateType requiredType do
      throwError "problem_spec adapter declaration shape mismatch: expected {{requiredType}}, got {{candidateType}}. Preserve the entire intended predicate, including global quantifiers and guards; add explicit task arguments without replacing the predicate by its value at that point."
    forallTelescopeReducing candidateType fun parameters _ => do
      unless parameters.size == arguments.size + 1 do
        throwError "problem_spec must expose implementation and every task argument explicitly"
      for parameter in parameters do
        unless (← parameter.fvarId!.getDecl).binderInfo.isExplicit do
          throwError "problem_spec implementation and task arguments must be explicit; preserve the original predicate when repairing"
"#
    ))
}

const RECOVERY_MARKER: &str = "\nrecovery_diagnostic: ";
fn previous_preparation(last: Option<&str>) -> Value {
    last.and_then(|s| s.split_once(RECOVERY_MARKER))
        .and_then(|(_, data)| {
            serde_json::Deserializer::from_str(data)
                .into_iter::<Value>()
                .next()
        })
        .and_then(Result::ok)
        .unwrap_or_else(|| json!({"last_error":last,"rejected_proposals":[]}))
}
fn validate_revised_points(points: &Points, previous: &Value) -> Result<()> {
    for (positive, point) in points
        .positive
        .iter()
        .map(|p| (true, p))
        .chain(points.negative.iter().map(|p| (false, p)))
    {
        if let Some(rejected) = previous["rejected_proposals"].as_array() {
            ensure!(
                !rejected
                    .iter()
                    .any(|case| case["proposed_positive"] == positive
                        && case["point"] == json!(point)),
                "repeated rejected/UNKNOWN proposal with unchanged label; revise the concrete point instead of retrying the same failed proof"
            );
        }
    }
    Ok(())
}
fn preparation_failure(audit: &Value, previous: &Value, reason: &str) -> anyhow::Error {
    let mut rejected = previous["rejected_proposals"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let mut checked = previous["checked_proposals"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    for case in audit["cases"].as_array().into_iter().flatten() {
        if case["reference_evidence"]["status"] == "pass" {
            let entry =
                json!({"point":case["point"], "proposed_positive":case["proposed_positive"]});
            if !checked.contains(&entry) {
                checked.push(entry);
            }
        } else if !rejected.contains(case) {
            rejected.push(case.clone());
        }
    }
    anyhow::anyhow!(
        "fixed suite unavailable; preparation diagnostics: {}{RECOVERY_MARKER}{}",
        audit["artifact"].as_str().unwrap_or("unavailable"),
        json!({"schema":"rust-native-fixed-recovery/v1","attempt":audit["attempt"],
            "reason":reason,"cases":audit["cases"],"rejected_proposals":rejected,"checked_proposals":checked,
            "diagnostic_artifact":audit["artifact"]})
    )
}

/// Resolve reviewed *public library* support, never a task file, implementation,
/// proof namespace or reference-derived candidate. This context is read-only and
/// supplied to isolated reference-consuming roles and, with a source-neutral
/// wrapper, immutable-target proof requests. It is not Lean source injection.
/// Public candidate generation/repair never receives a private reference here.
/// Keep the full module so transitive local helper dependencies are not guessed
/// by identifier substring or per-task metadata.
pub(super) fn reference_context(
    repository: &std::path::Path,
    support: &[String],
    reference: &str,
) -> Result<Value> {
    let mut modules = Vec::new();
    let mut standard = BTreeSet::new();
    let mut unresolved = BTreeSet::new();
    let mut pending: Vec<String> = support.iter().flat_map(|s| imports(s)).collect();
    let mut seen = BTreeSet::new();
    while let Some(module) = pending.pop() {
        if !seen.insert(module.clone()) {
            continue;
        }
        if module == "CleverImports" {
            let path = repository.join("clever-improving/CleverImports.lean");
            let source = std::fs::read_to_string(&path).with_context(|| {
                format!("reviewed support module unavailable: {}", path.display())
            })?;
            let source = without_lean_comments(&source)?;
            pending.extend(imports(&source));
            modules.push(json!({"module": module, "source": source}));
        } else if module == "Mathlib"
            || module.starts_with("Mathlib.")
            || module.starts_with("Std.")
        {
            standard.insert(module);
        } else {
            // No arbitrary module/path traversal or private proved-task import.
            unresolved.insert(module);
        }
    }
    // Lean primitive semantics must not be inferred from similarly named Python
    // APIs. Supply this general core dependency to every reference-consuming role,
    // independent of task ID, reference content and candidate selection.
    let core = pinned_char_dependency(repository)?;
    if core.is_none() {
        unresolved.insert("Init.Data.Char.Basic (pinned source unavailable)".into());
    }
    Ok(
        json!({"reference_specification":reference,"support_definitions":support,
        "reviewed_module_sources":modules,"standard_library_imports":standard,
        "core_dependency_sources":core.into_iter().collect::<Vec<_>>(),
        "unresolved_imports":unresolved}),
    )
}
fn pinned_lean_source(
    repository: &std::path::Path,
    relative: &str,
) -> Result<Option<(String, String)>> {
    let pin = std::fs::read_to_string(repository.join("lean-toolchain"))?;
    let pin = pin.trim();
    ensure!(
        !pin.is_empty()
            && !pin.contains("..")
            && pin
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || "-._/:".contains(c)),
        "unsupported Lean toolchain pin"
    );
    let elan = std::env::var_os("ELAN_HOME")
        .map(std::path::PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME").map(|home| std::path::PathBuf::from(home).join(".elan"))
        });
    let Some(elan) = elan else {
        return Ok(None);
    };
    let path = elan
        .join("toolchains")
        .join(pin.replace('/', "--").replace(':', "---"))
        .join("src/lean")
        .join(relative);
    let source = match std::fs::read_to_string(&path) {
        Ok(source) => source,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e).context("pinned public Lean source unavailable"),
    };
    Ok(Some((pin.to_owned(), source)))
}
fn pinned_char_dependency(repository: &std::path::Path) -> Result<Option<Value>> {
    pinned_lean_source(repository, "Init/Data/Char/Basic.lean")?
        .map(|(pin, source)| {
            Ok(json!({"module":"Init.Data.Char.Basic", "toolchain":pin,
            "source":without_lean_comments(&source)?}))
        })
        .transpose()
}
/// Small exact excerpts from the installed pinned *public* core, not task code
/// or inferred cross-language API names. Missing sources are reported as missing.
fn pinned_string_context(repository: &std::path::Path) -> Result<Value> {
    let mut excerpts = Vec::new();
    let mut unavailable = Vec::new();
    for (path, start, end) in [
        (
            "Init/Prelude.lean",
            "structure String where",
            "attribute [extern \"lean_string_mk\"] String.mk",
        ),
        (
            "Init/Data/String/Basic.lean",
            "def toList (s : String) : List Char :=",
            "/--",
        ),
        ("Lean/Parser/Syntax.lean", "def «prefix»", "\n"),
    ] {
        if let Some((pin, source)) = pinned_lean_source(repository, path)? {
            if let Some((_, tail)) = source.split_once(start) {
                if let Some((body, _)) = tail.split_once(end) {
                    let excerpt = without_lean_comments(&format!("{start}{body}"))?;
                    excerpts.push(
                        json!({"public_source":path,"toolchain":pin,"source_excerpt":excerpt}),
                    );
                    continue;
                }
            }
        }
        unavailable.push(path);
    }
    Ok(json!({"verified_public_excerpts":excerpts,"unavailable":unavailable}))
}
fn imports(source: &str) -> Vec<String> {
    source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("import "))
        .flat_map(|line| line.split_whitespace().map(str::to_owned))
        .collect()
}
/// Remove comments (including dataset annotations/test examples) but preserve
/// Lean strings, character literals and nested block-comment layout.
fn without_lean_comments(source: &str) -> Result<String> {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::new();
    let (mut i, mut depth, mut string, mut escaped) = (0, 0usize, false, false);
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if depth > 0 {
            if c == '/' && next == Some('-') {
                depth += 1;
                i += 2;
            } else if c == '-' && next == Some('/') {
                depth -= 1;
                i += 2;
            } else {
                out.push(if c == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if string {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                string = false;
            }
            i += 1;
        } else if c == '"' {
            string = true;
            out.push(c);
            i += 1;
        } else if c == '\'' && chars.get(i + 2) == Some(&'\'') {
            out.extend(chars[i..i + 3].iter());
            i += 3;
        } else if c == '\'' && next == Some('\\') {
            let start = i;
            i += 3; // opening quote, escape and its first character
            while i < chars.len() && chars[i] != '\'' {
                i += 1;
            }
            ensure!(
                i < chars.len(),
                "unterminated reviewed support character literal"
            );
            i += 1;
            out.extend(chars[start..i].iter());
        } else if c == '/' && next == Some('-') {
            depth = 1;
            out.push_str("  ");
            i += 2;
        } else if c == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(c);
            i += 1;
        }
    }
    ensure!(
        depth == 0 && !string,
        "unterminated reviewed support comment/string"
    );
    // Keep all declarations/order, not comment-sized padding in every request.
    Ok(out
        .lines()
        .filter(|line| !line.trim().is_empty())
        .collect::<Vec<_>>()
        .join("\n"))
}
pub fn n(s: impl Into<String>) -> NonEmpty {
    NonEmpty::new(s).expect("nonempty native diagnostic")
}
fn support(task: &PublicTask) -> Vec<String> {
    task.supporting_definitions()
        .iter()
        .map(|s| s.as_str().to_owned())
        .collect()
}
fn typed_fixed_values(task: &PublicTask, fixed: &FixedInputs) -> Result<()> {
    let desc = task.type_desc()?;
    for case in &fixed.cases {
        ensure!(
            matches!(case.validation, Evidence::Pass { .. }),
            "fixed case {} has no valid task value: {:?}",
            case.case.id.as_str(),
            case.validation
        );
        let point: Point = serde_json::from_str(case.case.input_output.as_str())?;
        desc.decode_point(&point.arguments, &point.output)
            .with_context(|| format!("fixed case {}", case.case.id.as_str()))?;
    }
    Ok(())
}
fn passed(c: Check) -> Evidence {
    Evidence::Pass {
        receipt: n(c.artifact),
        evidence: n(if c.native {
            "Lean checked; native_decide trust boundary"
        } else {
            "Lean checked exact proposition and audited axioms"
        }),
    }
}
fn unknown(s: &str) -> Evidence {
    Evidence::Unknown { reason: n(s) }
}
fn fixed_label_evidence(
    result: Option<(bool, Check)>,
    proposed_positive: bool,
    diagnostic: &std::path::Path,
    point_audit: &std::path::Path,
) -> Evidence {
    match result {
        Some((truth, checked)) if truth == proposed_positive => passed(checked),
        Some((truth, checked)) => Evidence::Fail {
            receipt: n(checked.artifact),
            evidence: n(format!(
                "reference proved polarity {truth}, opposite proposed label {proposed_positive}; proposal rejected; diagnostics: {}; point proof audit: {}",
                diagnostic.display(),
                point_audit.display()
            )),
        },
        None => unknown(&format!(
            "reference label remains UNKNOWN; preparation diagnostics: {}; point proof audit: {}",
            diagnostic.display(),
            point_audit.display()
        )),
    }
}
#[derive(Clone)]
pub struct BridgeAdapter {
    pub runtime: Arc<Runtime>,
    pub fast: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Text {
    text: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PythonChecker {
    source: String,
}
/// Core admission is independent of optional model self-review. Keep the same
/// first safe source, even when its auxiliary payload cannot be validated.
#[derive(Default, Deserialize)]
struct SourceResponse {
    // Mandatory exact field; never search code/candidate/metadata for a source.
    source: String,
    #[serde(default, deserialize_with = "public_aux_value")]
    audit: Option<Value>,
    #[serde(flatten)]
    untrusted_outer_fields: BTreeMap<String, Value>,
}
impl SourceResponse {
    fn validate_core(&self) -> Result<()> {
        validate_spec_source(&self.source)
    }
}
fn public_aux_value<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> std::result::Result<Option<Value>, D::Error> {
    // Distinguish absent audit from an explicitly emitted JSON null.
    Value::deserialize(d).map(Some)
}
#[cfg(test)]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    // Strict auxiliary-schema fixture, NOT the core admission response type.
    source: String,
    audit: SemanticAudit,
}

const AUDIT_SCHEMA: &str = "rust-native-public-clause-audit/v2";
const AUDIT_SCOPE: &str = "structural/heuristic model self-review only; not semantic entailment, completeness proof, AST equivalence, or evidence of model attention";
const MAX_AUDIT_BYTES: usize = 256 * 1024;
const CANDIDATE_OPERATION: &str = "decode the NLFP into complete Lean problem_spec source";
const REPAIR_OPERATION: &str =
    "repair the complete Lean source using the compiler diagnostic and the same decoder prompt";
const SPEC_SCHEMA: &str = r#"{"source":"complete Lean source including def problem_spec"}"#;

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct PublicClause {
    id: String,
    start_byte: usize,
    end_byte: usize,
    text: String,
}

/// A deterministic text ledger, not a linguistic parser. Inclusive punctuation
/// and newline splitting retains *all bytes*, including whitespace. IDs and spans
/// are supplied by the adapter, never invented or summarized by the model.
fn public_clauses(description: &str) -> Vec<PublicClause> {
    let (mut start, mut end) = (0, 0);
    let mut clauses: Vec<PublicClause> = Vec::new();
    for text in description.split_inclusive(['.', ';', '!', '?', '\n']) {
        end += text.len();
        if text.trim().is_empty() {
            if let Some(last) = clauses.last_mut() {
                last.text.push_str(text);
                last.end_byte = end;
                start = end;
            }
            // Initial whitespace belongs to the first substantive item.
            continue;
        }
        clauses.push(PublicClause {
            id: format!("public-clause-{:04}", clauses.len() + 1),
            start_byte: start,
            end_byte: end,
            text: description[start..end].to_owned(),
        });
        start = end;
    }
    if clauses.is_empty() && !description.is_empty() {
        clauses.push(PublicClause {
            id: "public-clause-0001".into(),
            start_byte: 0,
            end_byte: description.len(),
            text: description.into(),
        });
    }
    clauses
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum ClauseKind {
    Obligation,
    ExplicitGuard,
    DescriptiveDomain,
    Ambiguity,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct ClauseCoverage {
    clause_id: String,
    kind: ClauseKind,
    nlfp_statement: String,
    source_excerpt: String,
    interpretation: String,
    clarification: Option<String>,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum ConstraintKind {
    Input,
    Output,
    Representation,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Placement {
    AssertedInput,
    Guard,
    OutputRelation,
    Representation,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Authority {
    Public,
    UnresolvedInterpretation,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct IntroducedConstraint {
    kind: ConstraintKind,
    placement: Placement,
    clause_ids: Vec<String>,
    justification: String,
    source_excerpt: String,
    authority: Authority,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SemanticAudit {
    context_sha256: String,
    previous_source_sha256: Option<String>,
    coverage: Vec<ClauseCoverage>,
    constraints: Vec<IntroducedConstraint>,
    inventory_complete: bool,
    #[serde(default)]
    representation_review: Option<RepresentationReview>,
}

// In-process hashing only: no subprocesses, source temp files, or OS utility.
fn sha256(bytes: &[u8]) -> Result<String> {
    use std::fmt::Write;
    let digest = ring::digest::digest(&ring::digest::SHA256, bytes);
    let mut hash = String::with_capacity(64);
    for byte in digest.as_ref() {
        write!(&mut hash, "{byte:02x}")?;
    }
    Ok(hash)
}
fn json_sha256(value: &impl Serialize) -> Result<String> {
    sha256(&serde_json::to_vec(value)?)
}
/// Only fixed, trusted actions enter recovery. Detailed causes remain local;
/// never classify by matching arbitrary model/error text or echo it back.
#[derive(Clone, Copy, Debug)]
enum SpecIssue {
    SourceSafety,
    SourceSchema,
    AuditSchema,
    ClauseCoverage,
    SourceExcerpt,
    ContextBinding,
    PredecessorBinding,
    InputAuthority,
    SemanticLedger,
}
impl SpecIssue {
    fn feedback(self) -> ValidationFeedback {
        let (code, action) = match self {
            Self::SourceSafety => (
                "spec_source_safety",
                "Return complete safe Lean source without markdown fences or trust bypasses. Preserve the intended predicate and the original typed audit schema.",
            ),
            Self::SourceSchema => (
                "spec_source_schema",
                "Return nonempty complete Lean source including def problem_spec, together with the complete typed audit in the original schema.",
            ),
            Self::AuditSchema => (
                "spec_audit_schema",
                "Return the complete typed audit with nonempty bounded evidence and a complete constraint inventory. Match constraint kinds to placements and supply valid public justification IDs. Never truncate source or omit obligations to fit evidence bounds.",
            ),
            Self::ClauseCoverage => (
                "spec_clause_coverage",
                "Cover every exact supplied public clause ID exactly once, without invented or duplicate IDs. Retain each NLFP statement and interpretation; ambiguities require a public clarification question. Do not drop or weaken obligations.",
            ),
            Self::SourceExcerpt => (
                "spec_source_excerpt_absent",
                "Refresh each coverage and constraint source_excerpt from actual non-comment candidate Lean code. Copy exact excerpts, including literal contents; only existing whitespace runs outside literals/comments may vary. Do not change the predicate or semantic ledger to make an excerpt match.",
            ),
            Self::ContextBinding => (
                "spec_context_binding",
                "Copy the supplied audit_context_sha256 exactly into audit.context_sha256. Do not reuse an audit from another request or change the public context.",
            ),
            Self::PredecessorBinding => (
                "spec_predecessor_binding",
                "Copy the supplied previous_source_sha256 exactly into audit.previous_source_sha256, including null for initial generation. Bind repair to the supplied predecessor; do not invent a new predecessor.",
            ),
            Self::InputAuthority => (
                "spec_unsupported_input_authority",
                "Justify input restrictions using unambiguous supplied public clauses, not the signature alone. Unresolved grammar is neither an asserted input fact nor an evasion guard. A descriptive domain or explicit guard cannot become an asserted input obligation. Keep a separately explicit public guard distinct from uncertainty about another clause or an output convention; unrelated ambiguity does not erase that guard's public authority. Correct an audit classification only from the supplied public text, never by inventing authority or weakening the predicate. Retain genuine uncertainty and request public clarification when needed.",
            ),
            Self::SemanticLedger => (
                "spec_repair_semantic_ledger",
                "Preserve the supplied predecessor semantic ledger: clause kinds, original NLFP statements, interpretations, clarifications, constraint inventory and justifications. Mechanical repair may update source excerpts and bindings, not silently change guards, boundaries or obligations.",
            ),
        };
        ValidationFeedback::new(code, action)
    }
    fn code(self) -> &'static str {
        match self {
            Self::SourceSafety => "spec_source_safety",
            Self::SourceSchema => "spec_source_schema",
            Self::AuditSchema => "spec_audit_schema",
            Self::ClauseCoverage => "spec_clause_coverage",
            Self::SourceExcerpt => "spec_source_excerpt_absent",
            Self::ContextBinding => "spec_context_binding",
            Self::PredecessorBinding => "spec_predecessor_binding",
            Self::InputAuthority => "spec_unsupported_input_authority",
            Self::SemanticLedger => "spec_repair_semantic_ledger",
        }
    }
    fn check(self, condition: bool, diagnostic: &'static str) -> Result<()> {
        if condition {
            Ok(())
        } else {
            Err(anyhow::anyhow!(diagnostic)
                .context(self)
                .context(self.feedback()))
        }
    }
}
impl std::fmt::Display for SpecIssue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.code())
    }
}
impl std::error::Error for SpecIssue {}
fn with_validation_feedback(error: anyhow::Error, fallback: ValidationFeedback) -> anyhow::Error {
    if error.downcast_ref::<ValidationFeedback>().is_some() {
        error
    } else {
        error.context(fallback)
    }
}
fn bounded_audit_text(text: &str) -> Result<()> {
    SpecIssue::AuditSchema.check(
        !text.trim().is_empty() && text.len() <= 8192,
        "audit text must be nonempty and bounded (8192 bytes)",
    )
}
/// Deliberately not a Lean parser. Existing whitespace runs can change length
/// or newline style; they cannot be inserted/deleted to join/split identifiers
/// or operators. Literals/quoted identifiers are opaque and comments are barriers.
/// Unsupported raw/interpolated quoting disables the fallback, never guesses.
#[derive(Debug, PartialEq, Eq)]
enum ExcerptToken<'a> {
    Code(&'a str),
    Literal(&'a str),
    Space(&'a str),
    Comment(&'a str),
}
impl ExcerptToken<'_> {
    fn text(&self) -> &str {
        match self {
            Self::Code(s) | Self::Literal(s) | Self::Space(s) | Self::Comment(s) => s,
        }
    }
    fn same_modulo_run(&self, other: &Self) -> bool {
        matches!((self, other), (Self::Space(_), Self::Space(_))) || self == other
    }
}
fn excerpt_layout_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}
fn excerpt_tokens(source: &str) -> Option<Vec<ExcerptToken<'_>>> {
    let chars: Vec<(usize, char)> = source.char_indices().collect();
    let at = |i: usize| chars.get(i).map(|(_, c)| *c);
    let byte = |i: usize| chars.get(i).map_or(source.len(), |(b, _)| *b);
    let mut tokens = Vec::new();
    let mut i = 0;
    while let Some(c) = at(i) {
        let start = i;
        let kind = if excerpt_layout_space(c) {
            i += 1;
            while at(i).is_some_and(excerpt_layout_space) {
                i += 1;
            }
            0
        } else if c == '-' && at(i + 1) == Some('-') {
            i += 2;
            while at(i).is_some_and(|c| c != '\n') {
                i += 1;
            }
            1
        } else if c == '/' && at(i + 1) == Some('-') {
            let mut depth = 1usize;
            i += 2;
            while depth > 0 {
                at(i)?;
                if at(i) == Some('/') && at(i + 1) == Some('-') {
                    depth += 1;
                    i += 2;
                } else if at(i) == Some('-') && at(i + 1) == Some('/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            1
        } else if c == '"'
            || c == '«'
            || (c == '\'' && (at(i + 2) == Some('\'') || at(i + 1) == Some('\\')))
        {
            // Apostrophes within identifiers are not character openers.
            if c == '\''
                && i > 0
                && at(i - 1).is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'')
            {
                return None;
            }
            if c == '"' && i > 0 && matches!(at(i - 1), Some('r' | '#' | '!')) {
                return None;
            }
            let close = if c == '«' { '»' } else { c };
            i += 1;
            loop {
                let next = at(i)?;
                i += 1;
                if next == close {
                    break;
                }
                if next == '\\' && c != '«' {
                    at(i)?;
                    i += 1;
                }
            }
            2
        } else {
            i += 1;
            while let Some(next) = at(i) {
                if excerpt_layout_space(next)
                    || matches!(next, '"' | '«')
                    || (next == '/' && at(i + 1) == Some('-'))
                    || (next == '-' && at(i + 1) == Some('-'))
                    || (next == '\'' && (at(i + 2) == Some('\'') || at(i + 1) == Some('\\')))
                {
                    break;
                }
                i += 1;
            }
            3
        };
        let text = &source[byte(start)..byte(i)];
        tokens.push(match kind {
            0 => ExcerptToken::Space(text),
            1 => ExcerptToken::Comment(text),
            2 => ExcerptToken::Literal(text),
            _ => ExcerptToken::Code(text),
        });
    }
    Some(tokens)
}
fn exact_excerpt_match(source: &str, excerpt: &str) -> bool {
    // An exact substring must not borrow part of an identifier (notably x').
    // This is a lexical traceability check, not a semantic/linguistic judgment.
    let identifier_char = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'');
    source.match_indices(excerpt).any(|(start, _)| {
        let before = source[..start].chars().next_back();
        let after = source[start + excerpt.len()..].chars().next();
        !(before.is_some_and(identifier_char) && excerpt.starts_with(identifier_char)
            || after.is_some_and(identifier_char) && excerpt.ends_with(identifier_char))
    })
}
fn source_excerpt_matches(source: &str, comment_free: &str, excerpt: &str) -> bool {
    // No comments-only evidence, including when unsupported source quoting
    // disables normalization. This does not strip or normalize literal bytes.
    if excerpt.trim().is_empty()
        || without_lean_comments(excerpt).is_ok_and(|code| code.trim().is_empty())
    {
        return false;
    }
    let (Some(source_tokens), Some(excerpt_tokens)) =
        (excerpt_tokens(source), excerpt_tokens(excerpt))
    else {
        // Preserve only the old exact match for unsupported lexical forms;
        // also require original bytes so comment stripping cannot alter literals.
        return exact_excerpt_match(source, excerpt) && exact_excerpt_match(comment_free, excerpt);
    };
    if !excerpt_tokens
        .iter()
        .any(|t| matches!(t, ExcerptToken::Code(_) | ExcerptToken::Literal(_)))
        || excerpt_tokens
            .iter()
            .any(|t| matches!(t, ExcerptToken::Comment(_)))
    {
        return false;
    }
    // Exact matching first, within original non-comment segments. Unlike the
    // public-context comment stripper this preserves blank lines inside strings.
    let (mut start, mut end) = (0, 0);
    for token in &source_tokens {
        if matches!(token, ExcerptToken::Comment(_)) {
            if exact_excerpt_match(&source[start..end], excerpt) {
                return true;
            }
            start = end + token.text().len();
        }
        end += token.text().len();
    }
    if exact_excerpt_match(&source[start..end], excerpt) {
        return true;
    }
    source_tokens.windows(excerpt_tokens.len()).any(|window| {
        window
            .iter()
            .zip(&excerpt_tokens)
            .all(|(a, b)| a.same_modulo_run(b))
    })
}
#[cfg(test)]
fn validate_audit(
    source: &str,
    audit: &SemanticAudit,
    clauses: &[PublicClause],
    context_sha256: &str,
    previous: Option<(&str, &SemanticAudit)>,
) -> Result<()> {
    validate_audit_bound(
        source,
        audit,
        clauses,
        context_sha256,
        previous.map(|p| p.0),
        previous.map(|p| p.1),
    )
}
fn validate_audit_bound(
    source: &str,
    audit: &SemanticAudit,
    clauses: &[PublicClause],
    context_sha256: &str,
    previous_source: Option<&str>,
    previous_ledger: Option<&SemanticAudit>,
) -> Result<()> {
    SpecIssue::AuditSchema.check(
        serde_json::to_vec(audit)?.len() <= MAX_AUDIT_BYTES,
        "public audit evidence exceeds bound; never truncate source or omit clauses",
    )?;
    SpecIssue::ContextBinding.check(
        audit.context_sha256 == context_sha256,
        "stale public audit context hash",
    )?;
    SpecIssue::PredecessorBinding.check(
        audit.previous_source_sha256.as_deref() == previous_source,
        "missing/stale repair predecessor hash",
    )?;
    SpecIssue::AuditSchema.check(
        audit.inventory_complete,
        "introduced-constraint inventory must be complete",
    )?;
    SpecIssue::ClauseCoverage.check(
        audit.coverage.len() == clauses.len(),
        "missing public clause coverage",
    )?;
    let code = without_lean_comments(source)
        .context(SpecIssue::SourceSafety)
        .context(SpecIssue::SourceSafety.feedback())?;
    let excerpt = |text: &str| -> Result<()> {
        bounded_audit_text(text)?;
        SpecIssue::SourceExcerpt.check(
            source_excerpt_matches(source, &code, text),
            "audit source excerpt absent from non-comment candidate source",
        )
    };
    let mut seen = BTreeSet::new();
    for row in &audit.coverage {
        SpecIssue::ClauseCoverage.check(
            clauses.iter().any(|c| c.id == row.clause_id),
            "invented public clause ID",
        )?;
        SpecIssue::ClauseCoverage.check(
            seen.insert(&row.clause_id),
            "duplicate public clause coverage",
        )?;
        bounded_audit_text(&row.nlfp_statement)?;
        bounded_audit_text(&row.interpretation)?;
        excerpt(&row.source_excerpt)?;
        if let Some(question) = &row.clarification {
            bounded_audit_text(question)?;
        }
        SpecIssue::ClauseCoverage.check(
            row.kind != ClauseKind::Ambiguity || row.clarification.is_some(),
            "ambiguity requires a public clarification question",
        )?;
    }
    SpecIssue::AuditSchema.check(
        audit.constraints.len() <= 128,
        "introduced-constraint audit exceeds evidence bound",
    )?;
    for constraint in &audit.constraints {
        bounded_audit_text(&constraint.justification)?;
        excerpt(&constraint.source_excerpt)?;
        SpecIssue::AuditSchema.check(
            !constraint.clause_ids.is_empty(),
            "introduced constraint has no public justification IDs",
        )?;
        let mut ids = BTreeSet::new();
        for id in &constraint.clause_ids {
            SpecIssue::AuditSchema
                .check(ids.insert(id), "duplicate constraint justification ID")?;
            SpecIssue::AuditSchema.check(
                id == "public-signature" || seen.contains(id),
                "invented constraint justification ID",
            )?;
        }
        SpecIssue::AuditSchema.check(
            matches!(
                (&constraint.kind, &constraint.placement),
                (
                    ConstraintKind::Input,
                    Placement::AssertedInput | Placement::Guard
                ) | (ConstraintKind::Output, Placement::OutputRelation)
                    | (ConstraintKind::Representation, Placement::Representation)
            ),
            "constraint kind/placement mismatch",
        )?;
        let basis: Vec<_> = audit
            .coverage
            .iter()
            .filter(|r| constraint.clause_ids.contains(&r.clause_id))
            .collect();
        if constraint.kind == ConstraintKind::Input {
            SpecIssue::InputAuthority.check(
                constraint.authority == Authority::Public,
                "unresolved input grammar cannot become an asserted fact or an evasion guard",
            )?;
            SpecIssue::InputAuthority.check(
                !basis.is_empty() && basis.iter().all(|r| r.kind != ClauseKind::Ambiguity),
                "input restrictions need unambiguous public text, not a total signature alone",
            )?;
            if constraint.placement == Placement::AssertedInput {
                SpecIssue::InputAuthority.check(
                    basis
                        .iter()
                        .all(|r| r.kind == ClauseKind::Obligation && r.clarification.is_none()),
                    "a guard/descriptive domain/uncertainty cannot be asserted as an input obligation",
                )?;
            }
        }
        if constraint.authority == Authority::UnresolvedInterpretation {
            SpecIssue::AuditSchema.check(
                basis.iter().any(|r| r.clarification.is_some()),
                "unresolved interpretation needs a public clarification in coverage",
            )?;
        }
    }
    if let Some(old) = previous_ledger {
        // Mechanical repair may change APIs, binders and excerpts, not the
        // public interpretation/constraint ledger. This is self-report checking,
        // NOT an AST equivalence check or a semantic proof about either source.
        let meaning = |audit: &SemanticAudit| {
            let mut coverage = audit.coverage.clone();
            coverage.sort_by(|a, b| a.clause_id.cmp(&b.clause_id));
            for row in &mut coverage {
                row.source_excerpt.clear();
            }
            let mut constraints = audit.constraints.clone();
            for row in &mut constraints {
                row.source_excerpt.clear();
            }
            (coverage, constraints)
        };
        SpecIssue::SemanticLedger.check(
            meaning(audit) == meaning(old),
            "repair changed the public semantic ledger; preserve original NLFP and interpretation, do not silently alter guards/boundaries/constraints",
        )?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum AuditStatus {
    StructurallyValidated,
    Unresolved,
    Missing,
}
/// Assess only optional model evidence. No auxiliary failure rejects core source
/// or requests another response. Compile repair cannot manufacture a parent
/// ledger. An authorized public correction assesses its new ledger independently
/// while retaining the same predecessor hash checks.
fn assess_auxiliary(
    source: &str,
    raw: Option<&Value>,
    clauses: &[PublicClause],
    context: &str,
    previous: Option<&PublicAuditReceipt>,
    semantic_correction: bool,
) -> (AuditStatus, &'static str, Option<SemanticAudit>) {
    let Some(raw) = raw else {
        return (AuditStatus::Missing, "audit_missing", None);
    };
    if !serde_json::to_vec(raw).is_ok_and(|bytes| bytes.len() <= MAX_AUDIT_BYTES) {
        return (AuditStatus::Unresolved, SpecIssue::AuditSchema.code(), None);
    }
    let Ok(audit) = serde_json::from_value::<SemanticAudit>(raw.clone()) else {
        return (AuditStatus::Unresolved, SpecIssue::AuditSchema.code(), None);
    };
    if let Err(error) = validate_audit_bound(
        source,
        &audit,
        clauses,
        context,
        previous.map(|p| p.source_sha256.as_str()),
        previous
            .filter(|_| !semantic_correction)
            .and_then(|p| p.audit.as_ref()),
    ) {
        let code = error
            .downcast_ref::<SpecIssue>()
            .copied()
            .unwrap_or(SpecIssue::AuditSchema)
            .code();
        return (AuditStatus::Unresolved, code, None);
    }
    if !semantic_correction
        && previous.is_some_and(|p| p.audit_status != AuditStatus::StructurallyValidated)
    {
        return (AuditStatus::Unresolved, "audit_parent_unresolved", None);
    }
    // Explicit self-reported uncertainty is observable, not a semantic oracle.
    if audit
        .coverage
        .iter()
        .any(|c| c.kind == ClauseKind::Ambiguity || c.clarification.is_some())
        || audit
            .constraints
            .iter()
            .any(|c| c.authority == Authority::UnresolvedInterpretation)
    {
        return (
            AuditStatus::Unresolved,
            "audit_interpretation_unresolved",
            None,
        );
    }
    (
        AuditStatus::StructurallyValidated,
        "audit_structurally_validated",
        Some(audit),
    )
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum OuterAuxiliaryStatus {
    Absent,
    Unresolved,
}
/// A machine-owned envelope. Model field names/values stay entirely inside
/// `fields`; none can overwrite source, provenance, status, or task semantics.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedOuterAuxiliary {
    schema: String,
    status: OuterAuxiliaryStatus,
    reason_code: Option<String>,
    fields: BTreeMap<String, Value>,
}
impl UntrustedOuterAuxiliary {
    fn new(fields: BTreeMap<String, Value>) -> Self {
        let present = !fields.is_empty();
        Self {
            schema: "rust-native-untrusted-outer-auxiliary/v1".into(),
            status: if present {
                OuterAuxiliaryStatus::Unresolved
            } else {
                OuterAuxiliaryStatus::Absent
            },
            reason_code: present.then(|| "auxiliary_outer_fields_untrusted".into()),
            fields,
        }
    }
    fn validate_machine(&self) -> Result<()> {
        let present = !self.fields.is_empty();
        ensure!(
            self.schema == "rust-native-untrusted-outer-auxiliary/v1"
                && self.status
                    == if present {
                        OuterAuxiliaryStatus::Unresolved
                    } else {
                        OuterAuxiliaryStatus::Absent
                    }
                && self.reason_code.as_deref()
                    == present.then_some("auxiliary_outer_fields_untrusted"),
            "untrusted outer auxiliary envelope/status mismatch"
        );
        Ok(())
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PublicCorrectionAuthority {
    review: SemanticReview,
    public_support: Value,
}
impl PublicCorrectionAuthority {
    fn validate(
        &self,
        task: &PublicTask,
        nlfp: &NonEmpty,
        parent: &PublicAuditReceipt,
    ) -> Result<()> {
        self.review.validate()?;
        ensure!(
            self.review.status == SemanticReviewStatus::Violation,
            "semantic correction requires a public violation"
        );
        for finding in &self.review.findings {
            validate_finding_authority(finding, task, nlfp, &parent.source)?;
        }
        ensure!(
            self.review.correction.is_none(),
            "correction authority must use generic public instruction"
        );
        self.review.validate_context(&semantic_review_data(
            task,
            nlfp,
            &parent.source,
            self.public_support.clone(),
        ))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PublicAuditReceipt {
    schema: String,
    revision: String,
    validation_scope: String,
    // Machine provenance, independent of any model-supplied audit fields.
    source: String,
    source_sha256: String,
    public_sha256: String,
    nlfp_sha256: String,
    context_sha256: String,
    previous_source_sha256: Option<String>,
    previous_audit_sha256: Option<String>,
    public_correction: Option<PublicCorrectionAuthority>,
    nlfp_provenance: String,
    prompt_hashes: Value,
    selected_skills: Vec<Value>,
    public_clauses: Vec<PublicClause>,
    audit_status: AuditStatus,
    audit_reason_code: String,
    representation_review: RepresentationReview,
    // Only a structurally validated ledger goes here. Raw invalid/unresolved
    // self-report remains separately visible, never upgraded to verified data.
    audit: Option<SemanticAudit>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "public_aux_value"
    )]
    raw_public_audit: Option<Value>,
    // Separate from the requested audit's structural status. Extra fields are
    // always untrusted/unresolved, even when that requested audit is valid.
    untrusted_outer_auxiliary: UntrustedOuterAuxiliary,
}
impl PublicAuditReceipt {
    #[cfg(test)]
    fn new(
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        source: &str,
        audit: SemanticAudit,
        previous: Option<&Self>,
    ) -> Result<Self> {
        Self::from_response(
            input,
            nlfp,
            SourceResponse {
                source: source.into(),
                audit: Some(serde_json::to_value(audit)?),
                ..Default::default()
            },
            previous,
        )
    }
    #[cfg(test)]
    fn from_response(
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        response: SourceResponse,
        previous: Option<&Self>,
    ) -> Result<Self> {
        Self::from_response_with_authority(input, nlfp, response, previous, None)
    }
    fn from_response_with_authority(
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        response: SourceResponse,
        previous: Option<&Self>,
        public_correction: Option<PublicCorrectionAuthority>,
    ) -> Result<Self> {
        validate_spec_source(&response.source)?;
        let context_sha256 = json_sha256(&(input, nlfp))?;
        let clauses = public_clauses(input.task.natural_language());
        if let Some(parent) = previous {
            parent.validate_machine(input.task, nlfp, &context_sha256)?;
        }
        if let Some(authority) = &public_correction {
            authority.validate(
                input.task,
                nlfp,
                previous.context("correction missing immediate source receipt")?,
            )?;
        }
        let (audit_status, reason, audit) = assess_auxiliary(
            &response.source,
            response.audit.as_ref(),
            &clauses,
            &context_sha256,
            previous,
            public_correction.is_some(),
        );
        Ok(Self {
            schema: AUDIT_SCHEMA.into(),
            revision: AUDIT_REVISION.into(),
            validation_scope: AUDIT_SCOPE.into(),
            source_sha256: sha256(response.source.as_bytes())?,
            representation_review: representation_review(
                input.task.natural_language(),
                nlfp.as_str(),
                &response.source,
            ),
            source: response.source,
            public_sha256: json_sha256(input.task)?,
            nlfp_sha256: sha256(nlfp.as_str().as_bytes())?,
            context_sha256,
            previous_source_sha256: previous.map(|p| p.source_sha256.clone()),
            previous_audit_sha256: previous.map(json_sha256).transpose()?,
            public_correction,
            nlfp_provenance: "original_advisory_not_regenerated".into(),
            prompt_hashes: json!({"encoder":sha256(input.prompts.encoder.as_str().as_bytes())?,
                "generator":sha256(input.prompts.generator.as_str().as_bytes())?,
                "decoder":sha256(input.prompts.decoder.as_str().as_bytes())?}),
            selected_skills: input
                .skills
                .iter()
                .map(|s| {
                    Ok(json!({"id":s.id,
                "content_sha256":sha256(s.content.as_str().as_bytes())?}))
                })
                .collect::<Result<_>>()?,
            public_clauses: clauses,
            audit_status,
            audit_reason_code: reason.into(),
            audit,
            raw_public_audit: response.audit,
            untrusted_outer_auxiliary: UntrustedOuterAuxiliary::new(
                response.untrusted_outer_fields,
            ),
        })
    }
    fn directory(
        work: &std::path::Path,
        task: &PublicTask,
        candidate: &Candidate,
    ) -> Result<std::path::PathBuf> {
        Ok(work
            .join("public-semantic-audit")
            .join(sha256(candidate.spec.as_str().as_bytes())?)
            .join(format!(
                "{}-{}",
                json_sha256(task)?,
                sha256(candidate.nlfp.as_str().as_bytes())?
            )))
    }
    fn save(&self, work: &std::path::Path, task: &PublicTask, candidate: &Candidate) -> Result<()> {
        self.validate_machine(task, &candidate.nlfp, &self.context_sha256)?;
        ensure!(
            self.source == candidate.spec.as_str(),
            "machine provenance/source mismatch"
        );
        let path = Self::directory(work, task, candidate)?.join(format!(
            "{}-{}.json",
            self.context_sha256,
            json_sha256(self)?
        ));
        // MAX_AUDIT_BYTES bounds structural assessment, not lossless evidence
        // retention. Oversize auxiliary data is unresolved, never a source veto.
        if path.exists() {
            let existing = Self::read(&path)?;
            ensure!(
                serde_json::to_value(&existing)? == serde_json::to_value(self)?,
                "public audit digest collision; refusing to overwrite source provenance"
            );
            return Ok(());
        }
        crate::runtime::circuit::atomic_json(&path, self)
    }
    fn read(path: &std::path::Path) -> Result<Self> {
        serde_json::from_slice(&std::fs::read(path)?)
            .context("invalid machine public audit receipt")
    }
    fn load(
        work: &std::path::Path,
        task: &PublicTask,
        candidate: &Candidate,
        context: Option<&str>,
    ) -> Result<Self> {
        let directory = Self::directory(work, task, candidate)?;
        let mut paths = std::fs::read_dir(&directory)
            .context("missing machine source provenance sidecar; never invent provenance from model self-review")?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        // Ignore in-progress atomic-write temporaries, not failed/stale JSON
        // receipts. A malformed committed receipt is an error, never fallback.
        paths.retain(|p| p.extension().is_some_and(|e| e == "json"));
        if let Some(context) = context {
            let prefix = format!("{context}-");
            paths.retain(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with(&prefix))
            });
        }
        // Candidate's paper schema intentionally carries source/NLFP only. For
        // identical identities choose a deterministic content-ordered receipt;
        // retain ALL emitted audits/repair attempts, never overwrite provenance
        // or interpret receipt ordering as semantic quality or model attention.
        paths.sort();
        ensure!(!paths.is_empty(), "missing public audit context");
        let path = &paths[0];
        let receipt = Self::read(path)?;
        ensure!(
            receipt.source == candidate.spec.as_str(),
            "stale public audit exact source"
        );
        ensure!(
            context.is_none_or(|c| c == receipt.context_sha256),
            "stale selected context"
        );
        ensure!(
            path.file_name().and_then(|s| s.to_str())
                == Some(&format!(
                    "{}-{}.json",
                    receipt.context_sha256,
                    json_sha256(&receipt)?
                )),
            "public audit filename/context/digest mismatch"
        );
        let expected_context = receipt.context_sha256.clone();
        let mut history = vec![receipt];
        let mut seen = BTreeSet::new();
        // Follow actual machine source/audit digests, including no-op repairs.
        // Missing provenance is infrastructure failure, never an invented audit.
        loop {
            let current = history.last().expect("nonempty source history");
            current.validate_machine(task, &candidate.nlfp, &expected_context)?;
            ensure!(
                seen.insert(json_sha256(current)?),
                "cyclic public source history"
            );
            let Some(hash) = &current.previous_source_sha256 else {
                break;
            };
            let digest = current
                .previous_audit_sha256
                .as_deref()
                .context("missing predecessor digest")?;
            ensure!(
                [hash.as_str(), digest]
                    .iter()
                    .all(|h| h.len() == 64 && h.bytes().all(|c| c.is_ascii_hexdigit())),
                "invalid predecessor source/audit hash"
            );
            let parent_path = work
                .join("public-semantic-audit")
                .join(hash)
                .join(format!("{}-{}", current.public_sha256, current.nlfp_sha256))
                .join(format!("{}-{digest}.json", current.context_sha256));
            let parent =
                Self::read(&parent_path).context("missing/invalid repair predecessor audit")?;
            ensure!(
                json_sha256(&parent)? == digest && parent.source_sha256 == *hash,
                "stale repair predecessor audit digest/binding"
            );
            history.push(parent);
        }
        // Replay evidence classification oldest first. A corrupted status or
        // fabricated validated ledger is not silently downgraded on reload.
        for i in (0..history.len()).rev() {
            let current = &history[i];
            if let Some(authority) = &current.public_correction {
                authority.validate(
                    task,
                    &candidate.nlfp,
                    history
                        .get(i + 1)
                        .context("correction missing predecessor")?,
                )?;
            }
            let (status, reason, audit) = assess_auxiliary(
                &current.source,
                current.raw_public_audit.as_ref(),
                &current.public_clauses,
                &current.context_sha256,
                history.get(i + 1),
                current.public_correction.is_some(),
            );
            ensure!(
                current.audit_status == status
                    && current.audit_reason_code == reason
                    && serde_json::to_value(&current.audit)? == serde_json::to_value(audit)?,
                "public auxiliary audit status/ledger mismatch"
            );
        }
        Ok(history.remove(0))
    }
    fn validate_machine(&self, task: &PublicTask, nlfp: &NonEmpty, context: &str) -> Result<()> {
        ensure!(
            self.nlfp_provenance == "original_advisory_not_regenerated",
            "invalid NLFP provenance"
        );
        ensure!(
            self.public_correction.is_none() || self.previous_source_sha256.is_some(),
            "correction missing predecessor"
        );
        self.untrusted_outer_auxiliary.validate_machine()?;
        ensure!(
            self.schema == AUDIT_SCHEMA
                && self.revision == AUDIT_REVISION
                && self.validation_scope == AUDIT_SCOPE,
            "stale public audit protocol/revision"
        );
        ensure!(
            self.source_sha256 == sha256(self.source.as_bytes())?
                && self.public_sha256 == json_sha256(task)?
                && self.nlfp_sha256 == sha256(nlfp.as_str().as_bytes())?
                && self.public_clauses == public_clauses(task.natural_language()),
            "stale public audit source/task/NLFP binding"
        );
        ensure!(
            self.context_sha256 == context,
            "stale repair predecessor audit binding"
        );
        ensure!(
            self.previous_source_sha256.is_some() == self.previous_audit_sha256.is_some(),
            "missing repair predecessor audit digest"
        );
        ensure!(
            self.representation_review
                == representation_review(task.natural_language(), nlfp.as_str(), &self.source),
            "stale machine representation review"
        );
        validate_spec_source(&self.source)
    }
}
#[derive(Debug, Deserialize)]
#[serde(untagged)]
pub(super) enum Judgment {
    Known(bool),
    Unknown(()),
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Alignment {
    pub equivalent: Judgment,
    pub explanation: String,
}
impl Alignment {
    pub(super) fn validate(&self) -> Result<()> {
        NonEmpty::new(self.explanation.clone()).map(|_| ())
    }
    fn into_evidence(self, receipt: &str) -> Evidence {
        match self.equivalent {
            Judgment::Known(true) => Evidence::Pass {
                receipt: n(receipt),
                evidence: n(self.explanation),
            },
            Judgment::Known(false) => Evidence::Fail {
                receipt: n(receipt),
                evidence: n(self.explanation),
            },
            Judgment::Unknown(()) => unknown(&self.explanation),
        }
    }

    fn consensus(first: Self, second: Self, receipt: &str) -> Evidence {
        let explanation = format!(
            "judge 1: {}; judge 2: {}",
            first.explanation, second.explanation
        );
        match (first.equivalent, second.equivalent) {
            (Judgment::Known(true), Judgment::Known(true)) => Evidence::Pass {
                receipt: n(receipt),
                evidence: n(explanation),
            },
            (Judgment::Known(false), Judgment::Known(false)) => Evidence::Fail {
                receipt: n(receipt),
                evidence: n(explanation),
            },
            _ => unknown(&format!(
                "independent intent judgments disagree or remain unresolved; {explanation}"
            )),
        }
    }
    fn challenged_consensus(
        first: Self,
        second: Self,
        challenger: Option<Self>,
        receipt: &str,
    ) -> Evidence {
        let initial_pass = matches!(
            (&first.equivalent, &second.equivalent),
            (Judgment::Known(true), Judgment::Known(true))
        );
        if !initial_pass {
            return Self::consensus(first, second, receipt);
        }
        let base = format!(
            "judge 1: {}; judge 2: {}",
            first.explanation, second.explanation
        );
        match challenger {
            Some(Self {
                equivalent: Judgment::Known(true),
                explanation,
            }) => Evidence::Pass {
                receipt: n(receipt),
                evidence: n(format!("{base}; independent challenge: {explanation}")),
            },
            Some(Self { explanation, .. }) => unknown(&format!(
                "independent challenge did not confirm PASS; {base}; challenge: {explanation}"
            )),
            None => unknown(&format!("independent challenge missing; {base}")),
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Points {
    positive: Vec<Point>,
    negative: Vec<Point>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InputProposals {
    positive_inputs: Vec<Vec<Value>>,
    negative_inputs: Vec<Vec<Value>>,
}
impl Response for InputProposals {
    fn validate(&self) -> Result<()> {
        ensure!(
            self.positive_inputs.len() + self.negative_inputs.len() <= 200,
            "too many proposed inputs"
        );
        Ok(())
    }
}
impl InputProposals {
    fn validate_for(
        &self,
        desc: &crate::interop::TypeDesc,
        positive: usize,
        negative: usize,
    ) -> Result<()> {
        self.validate()?;
        ensure!(
            self.positive_inputs.len() == positive && self.negative_inputs.len() == negative,
            "return exactly the requested input counts"
        );
        for args in self.positive_inputs.iter().chain(&self.negative_inputs) {
            desc.decode_arguments(args)?;
        }
        Ok(())
    }
    fn reject_repeated(&self, previous: &Value) -> Result<()> {
        for (positive, args) in self
            .positive_inputs
            .iter()
            .map(|a| (true, a))
            .chain(self.negative_inputs.iter().map(|a| (false, a)))
        {
            if let Some(rejected) = previous["rejected_proposals"].as_array() {
                ensure!(
                    !rejected
                        .iter()
                        .any(|entry| entry["proposed_positive"] == positive
                            && entry["point"]["arguments"] == json!(args)),
                    "repeated rejected or UNKNOWN input/polarity; revise the input"
                );
            }
        }
        Ok(())
    }
}
trait Response {
    fn validate(&self) -> Result<()>;
}
impl Response for Text {
    fn validate(&self) -> Result<()> {
        NonEmpty::new(self.text.clone()).map(|_| ())
    }
}
impl Response for crate::metrics::llm_as_judgement::Output {
    fn validate(&self) -> Result<()> {
        crate::metrics::llm_as_judgement::Output::validate(self)
    }
}
impl Response for Alignment {
    fn validate(&self) -> Result<()> {
        Alignment::validate(self)
    }
}
impl Response for Points {
    fn validate(&self) -> Result<()> {
        for point in self.positive.iter().chain(&self.negative) {
            ensure!(
                !point.arguments.is_empty(),
                "zero-arity task point unsupported"
            );
        }
        Ok(())
    }
}
impl Points {
    fn validate_counts(&self, positive: usize, negative: usize) -> Result<()> {
        self.validate()?;
        ensure!(
            self.positive.len() >= positive && self.negative.len() >= negative,
            "missing requested positive/negative testcase coverage"
        );
        Ok(())
    }
    fn validate_typed(&self, desc: &crate::interop::TypeDesc) -> Result<()> {
        for point in self.positive.iter().chain(&self.negative) {
            desc.decode_point(&point.arguments, &point.output)?;
        }
        Ok(())
    }
}
fn validate_final_candidate_source(source: &str) -> Result<()> {
    validate_spec_source(source)
}

fn validate_spec_source(source: &str) -> Result<()> {
    Runtime::safe_source(source).context(SpecIssue::SourceSafety.feedback())?;
    SpecIssue::SourceSchema.check(
        source.contains("def problem_spec"),
        "missing problem_spec declaration",
    )?;
    NonEmpty::new(source.to_owned())
        .map(|_| ())
        .context(SpecIssue::SourceSchema.feedback())
}
fn validate_selection(ids: &[String], skills: &[Skill], limit: usize) -> Result<()> {
    ensure!(ids.len() <= limit, "selected skill count exceeds {limit}");
    ensure!(
        ids.iter().collect::<BTreeSet<_>>().len() == ids.len(),
        "duplicate selected skill IDs"
    );
    for id in ids {
        ensure!(
            skills.iter().any(|s| s.id.as_str() == id),
            "unknown selected skill ID {id:?}; select only from the supplied skill IDs"
        );
    }
    Ok(())
}
fn validate_learned_text(text: &str, training_ids: &[String]) -> Result<()> {
    let token_char = |c: char| c.is_alphanumeric() || matches!(c, '_' | '-');
    for id in training_ids.iter().filter(|id| !id.is_empty()) {
        for (start, _) in text.match_indices(id) {
            let end = start + id.len();
            ensure!(
                text[..start].chars().next_back().is_some_and(token_char)
                    || text[end..].chars().next().is_some_and(token_char),
                "learned guidance echoes an exact training task ID"
            );
        }
    }
    for marker in [
        "reference_specification",
        "training_reference",
        "ground_truth_spec",
        "private_rationale",
        "ISOLATED-",
        "PRIVATE_REFERENCE",
        "recovery_diagnostic:",
    ] {
        ensure!(
            !text.contains(marker),
            "learned guidance echoes a private payload marker"
        );
    }
    ensure!(
        !text.split_whitespace().any(|token| {
            [
                "/tmp/",
                "/data/",
                "runs/",
                "lean-work/",
                "physical-calls/",
                ".native-lifecycle/",
            ]
            .iter()
            .any(|prefix| token.contains(prefix))
        }),
        "learned guidance echoes an artifact path"
    );
    Ok(())
}
const NO_NEW_LESSON: &str =
    "No new lesson: the current record does not establish a reusable failure mechanism.";

fn public_compiler_learning_evidence(feedback: &Feedback) -> Option<String> {
    let Evidence::Fail { evidence, .. } = &feedback.compilation else {
        return None;
    };
    let diagnostic = evidence
        .as_str()
        .lines()
        .filter_map(|line| line.find("error:").map(|at| &line[at..]))
        .filter(|line| validate_learned_text(line, &[]).is_ok())
        .collect::<Vec<_>>()
        .join("\n");
    (!diagnostic.is_empty()).then(|| diagnostic.chars().take(2400).collect())
}

fn failed_learning_channels(feedback: &Feedback) -> Vec<&'static str> {
    [
        ("alignment", Some(&feedback.alignment)),
        ("compilation", Some(&feedback.compilation)),
        ("computable", feedback.computable.as_ref()),
        ("canonical", feedback.canonical.as_ref()),
    ]
    .into_iter()
    .filter_map(|(name, evidence)| matches!(evidence, Some(Evidence::Fail { .. })).then_some(name))
    .collect()
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct LearningLesson {
    channel: String,
    mechanism: NonEmpty,
    rule: NonEmpty,
    apply_when: NonEmpty,
    do_not_apply_when: NonEmpty,
}

impl LearningLesson {
    fn validate(&self, failed: &[&str], ids: &[String]) -> Result<()> {
        ensure!(
            failed.contains(&self.channel.as_str()),
            "lesson cites a non-failing channel"
        );
        for field in [
            &self.mechanism,
            &self.rule,
            &self.apply_when,
            &self.do_not_apply_when,
        ] {
            ensure!(
                field.as_str().chars().count() <= 800,
                "lesson field exceeds budget"
            );
            validate_learned_text(field.as_str(), ids)?;
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LessonResponse {
    lesson: Option<LearningLesson>,
}

fn eligible_lessons(records: &[TrainingRecord], bundle: &Bundle) -> Vec<LearningLesson> {
    records
        .iter()
        .filter_map(|record| {
            if record.error.is_some() || record.candidate.is_none() {
                return None;
            }
            let lesson: LearningLesson =
                serde_json::from_str(record.suggestion.as_ref()?.as_str()).ok()?;
            lesson
                .validate(
                    &failed_learning_channels(record.feedback.as_ref()?),
                    &bundle.training_ids,
                )
                .ok()?;
            Some(lesson)
        })
        .collect()
}

fn validate_aggregate(aggregate: &Aggregate, bundle: &Bundle, budgets: &Budgets) -> Result<()> {
    for text in [
        aggregate.prompts.encoder.as_str(),
        aggregate.prompts.generator.as_str(),
        aggregate.prompts.decoder.as_str(),
    ] {
        validate_learned_text(text, &bundle.training_ids)?;
    }
    for skill in &aggregate.skill_updates {
        validate_learned_text(skill.id.as_str(), &bundle.training_ids)?;
        validate_learned_text(skill.content.as_str(), &bundle.training_ids)?;
    }
    ensure!(
        aggregate.prompts.encoder.as_str().chars().count() <= 5000
            && aggregate.prompts.generator.as_str().chars().count() <= 5000
            && aggregate.prompts.decoder.as_str().chars().count() <= 5000,
        "learned prompts exceed compact guidance budget"
    );
    // Compare updates against the resulting library, not merely each other.
    // Updating an existing ID can legitimately replace its own content.
    let replaced: BTreeSet<_> = aggregate
        .skill_updates
        .iter()
        .map(|s| s.id.as_str())
        .collect();
    let existing: BTreeSet<_> = bundle
        .skills
        .iter()
        .filter(|s| !replaced.contains(s.id.as_str()))
        .map(|s| guidance_key(s.content.as_str()))
        .collect();
    let mut seen_content = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut created = 0;
    let mut updated = 0;
    for skill in &aggregate.skill_updates {
        let content_key = guidance_key(skill.content.as_str());
        ensure!(
            !existing.contains(&content_key) && seen_content.insert(content_key),
            "duplicate or redundant skill guidance"
        );
        ensure!(seen.insert(skill.id.as_str()), "duplicate skill update ID");
        ensure!(
            skill.content.as_str().chars().count() <= budgets.skill_chars,
            "skill content exceeds configured limit"
        );
        if bundle.skills.iter().any(|s| s.id == skill.id) {
            updated += 1;
        } else {
            created += 1;
        }
    }
    ensure!(
        created <= budgets.new_skills && updated <= budgets.updated_skills,
        "skill updates exceed configured creation/update budgets"
    );
    Ok(())
}
fn validate_repair_feedback(feedback: &Feedback) -> Result<()> {
    ensure!(
        matches!(&feedback.compilation, Evidence::Fail { .. })
            || matches!(&feedback.computable, Some(Evidence::Fail { .. })),
        "repair requires definitive public compilation or point disagreement; UNKNOWN and independent alignment are not counterexamples"
    );
    Ok(())
}
fn prior_audit_evidence(previous: Option<&PublicAuditReceipt>) -> Result<Value> {
    Ok(json!({
        "previous_source_sha256":previous.map(|p| &p.source_sha256),
        "prior_audit_status":previous.map(|p| p.audit_status),
        "prior_audit_reason_code":previous.map(|p| &p.audit_reason_code),
        "prior_untrusted_outer_auxiliary_status":previous.map(|p| p.untrusted_outer_auxiliary.status),
        "prior_untrusted_outer_auxiliary_reason_code":previous.map(|p| &p.untrusted_outer_auxiliary.reason_code),
        "previous_public_audit":previous.and_then(|p| p.audit.as_ref()),
        "prior_public_audit_sha256":previous.map(json_sha256).transpose()?,
        "prior_raw_public_audit_sha256":previous.and_then(|p| p.raw_public_audit.as_ref()).map(json_sha256).transpose()?,
        "auxiliary_audit_scope":"Optional structural self-review only, not semantic proof or repair authority. Preserve public task and original NLFP. Preserve a supplied structurally validated ledger as repair intent; unresolved/missing prior evidence is not a verified ledger. Never weaken the predicate to satisfy self-review."
    }))
}
fn persist_repair_attempt(
    work: &std::path::Path,
    previous: &PublicAuditReceipt,
    result: &PublicAuditReceipt,
) -> Result<()> {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let path = work
        .join("public-semantic-audit")
        .join(&result.source_sha256)
        .join(format!(
            "repair-attempt-{}-{}-{}.json",
            std::process::id(),
            crate::runtime::circuit::now_ms(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
    crate::runtime::circuit::atomic_json(
        &path,
        &json!({
            "schema":"rust-native-public-repair-attempt/v2","revision":REVISION,
            "audit_status":result.audit_status,"audit_reason_code":result.audit_reason_code,
            "previous_audit_status":previous.audit_status,"previous_audit_reason_code":previous.audit_reason_code,
            "untrusted_outer_auxiliary_status":result.untrusted_outer_auxiliary.status,
            "untrusted_outer_auxiliary_reason_code":result.untrusted_outer_auxiliary.reason_code,
            "previous_untrusted_outer_auxiliary_status":previous.untrusted_outer_auxiliary.status,
            "source_sha256":result.source_sha256,"previous_source_sha256":previous.source_sha256,
            "nlfp_provenance":result.nlfp_provenance,
            "operation":if result.public_correction.is_some() { "public_source_correction" } else { "compile_repair" },
            "audit_sha256":json_sha256(result)?,"previous_audit_sha256":json_sha256(previous)?,
            "public_sha256":result.public_sha256,"context_sha256":result.context_sha256,
            "source_changed":result.source_sha256 != previous.source_sha256,
            "status":if result.source_sha256 == previous.source_sha256 { "source_unchanged" } else { "source_changed" },
            "scope":"repair emission only, not compilation readiness or semantic proof; unchanged source retains its previous compiler outcome until the configured next check"
        }),
    )
}
fn persist_compiler_readiness(
    work: &std::path::Path,
    audit: &PublicAuditReceipt,
    check: &Check,
) -> Result<()> {
    let readiness = if check.ok {
        "accepted"
    } else if check.definitive_rejection {
        "rejected"
    } else {
        "unresolved"
    };
    let path = work
        .join("public-semantic-audit")
        .join(&audit.source_sha256)
        .join(format!(
            "compiler-{}.json",
            json_sha256(&(json_sha256(audit)?, &check.artifact))?
        ));
    let data = json!({
        "schema":"rust-native-public-compiler-readiness/v2", "revision":REVISION,
        "audit_status":audit.audit_status,"audit_reason_code":audit.audit_reason_code,
        "untrusted_outer_auxiliary_status":audit.untrusted_outer_auxiliary.status,
        "untrusted_outer_auxiliary_reason_code":audit.untrusted_outer_auxiliary.reason_code,
        "audit_sha256":json_sha256(audit)?,
        "source_sha256":audit.source_sha256,"public_sha256":audit.public_sha256,
        "context_sha256":audit.context_sha256,"readiness":readiness,
        "exact_check_receipt":check.artifact,"ok":check.ok,
        "definitive_rejection":check.definitive_rejection,
        "diagnostic_sha256":sha256(check.diagnostic.as_bytes())?,
        "scope":"exact-source compilation only; neither semantic proof nor clause entailment"
    });
    if path.exists() {
        ensure!(
            serde_json::from_slice::<Value>(&std::fs::read(&path)?)? == data,
            "compiler provenance collision; refusing overwrite"
        );
        Ok(())
    } else {
        crate::runtime::circuit::atomic_json(&path, &data)
    }
}
fn compilation_evidence(c: Check) -> Evidence {
    if c.ok {
        Evidence::Pass {
            receipt: n(c.artifact),
            evidence: n(
                "Lean accepted source compilation; not semantic alignment or a proof of the specification",
            ),
        }
    } else if c.definitive_rejection {
        Evidence::Fail {
            receipt: n(c.artifact),
            evidence: n(format!(
                "Lean rejected compilation; not a semantic counterexample\n{}",
                c.diagnostic
            )),
        }
    } else {
        unknown(&format!(
            "Lean compilation unresolved; not definitive rejection; receipt: {}\n{}",
            c.artifact, c.diagnostic
        ))
    }
}
/// A proof checks the candidate proposition, not the authority of a proposed
/// label. Only a separately checked reference label can refute the candidate.
/// Preserve public disagreements as unresolved evidence, never repair triggers.
fn point_disagreement(
    case: &TestCase,
    point: &Point,
    truth: bool,
    check: Check,
    point_audit: &std::path::Path,
    reference_receipt: Option<Value>,
) -> FeedbackCase {
    let reference_checked = reference_receipt.is_some();
    let mut transcript = json!({
        "case":case,
        "point":point,
        "expected":case.positive,
        "proved":truth,
        "candidate_checked":check.artifact,
        "candidate_point_audit":point_audit,
        "reference":reference_receipt,
        "label_source":if reference_checked { "reference label independently checked" } else { "unverified public model proposal; not a semantic oracle" },
    });
    if reference_checked {
        FeedbackCase::Disagreement(transcript)
    } else {
        transcript["reason"] = json!(
            "candidate proposition proved opposite to an unverified public model label; label correctness remains UNKNOWN, not a semantic counterexample or repair authority"
        );
        FeedbackCase::Unresolved(transcript)
    }
}
fn feedback_result(
    checked: Vec<serde_json::Value>,
    unresolved: Vec<serde_json::Value>,
    disagreements: Vec<serde_json::Value>,
) -> Result<Evidence> {
    feedback_result_with_metric(checked, unresolved, disagreements, false)
}

fn feedback_result_with_metric(
    checked: Vec<serde_json::Value>,
    unresolved: Vec<serde_json::Value>,
    disagreements: Vec<serde_json::Value>,
    proof_metric: bool,
) -> Result<Evidence> {
    let transcript = serde_json::json!({
        "checked": checked.clone(),
        "unresolved": unresolved.clone(),
        "disagreements": disagreements.clone(),
    });
    if proof_metric
        && transcript["disagreements"]
            .as_array()
            .is_some_and(Vec::is_empty)
    {
        return Ok(crate::metrics::proof_validation::Output::from_legacy(
            "concrete-taskcase",
            checked,
            unresolved,
            disagreements,
            "lean-proof-validation/v1",
        )
        .into_evidence());
    }
    if !transcript["disagreements"]
        .as_array()
        .is_some_and(Vec::is_empty)
    {
        return point_failure(&transcript);
    }
    if !transcript["unresolved"]
        .as_array()
        .is_some_and(Vec::is_empty)
    {
        return Ok(unknown(&format!(
            "one or more concrete cases remain UNKNOWN; checked cases and point-audit receipts retained: {transcript}"
        )));
    }
    Ok(Evidence::Pass {
        receipt: n(serde_json::to_string(&transcript)?),
        evidence: n("all supplied concrete testcase labels checked; finite evidence only"),
    })
}
fn point_failure(transcript: &Value) -> Result<Evidence> {
    Ok(Evidence::Fail {
        receipt: n(serde_json::to_string(transcript)?),
        evidence: n(format!(
            "opposite concrete proposition independently checked; finite point disagreement only; per-case audit: {transcript}"
        )),
    })
}
fn persist_semantic_review_receipt(
    work: &std::path::Path,
    data: &Value,
) -> Result<std::path::PathBuf> {
    let path = work
        .join("public-semantic-review")
        .join(format!("{}.json", json_sha256(data)?));
    if path.exists() {
        ensure!(
            serde_json::from_slice::<Value>(&std::fs::read(&path)?)? == *data,
            "semantic review receipt collision"
        );
    } else {
        crate::runtime::circuit::atomic_json(&path, data)?;
    }
    Ok(path)
}

/// One initial review, at most one source correction and one re-review. No
/// outcome here is Lean evidence; every failure preserves the last safe source.
async fn bounded_semantic_review<R, RF, C, CF, S>(
    first: NonEmpty,
    mut review: R,
    correct: C,
    mut save: S,
) -> Result<NonEmpty>
where
    R: FnMut(NonEmpty) -> RF,
    RF: std::future::Future<Output = Result<ReviewedSemantic>>,
    C: FnOnce(NonEmpty, SemanticReview) -> CF,
    CF: std::future::Future<Output = Result<NonEmpty>>,
    S: FnMut(
        &NonEmpty,
        Option<&ReviewedSemantic>,
        Option<String>,
        bool,
        Option<&NonEmpty>,
    ) -> Result<()>,
{
    let initial = match review(first.clone()).await {
        Ok(value) => value,
        Err(error) => {
            save(
                &first,
                None,
                Some(format!("review failed: {error:#}")),
                false,
                None,
            )?;
            if crate::runtime::llm::retryable_task_error(&error) {
                return Err(error);
            }
            return Ok(first);
        }
    };
    save(&first, Some(&initial), None, false, None)?;
    if initial.repair_route != RepairRoute::CorrectBounded
        || initial.effective_status != SemanticReviewStatus::Violation
        || initial.validation_error.is_some()
    {
        return Ok(first);
    }
    let corrected = match correct(first.clone(), actionable_review(&initial.review)).await {
        Ok(value) => value,
        Err(error) => {
            save(
                &first,
                Some(&initial),
                Some(format!("correction failed: {error:#}")),
                true,
                None,
            )?;
            if crate::runtime::llm::retryable_task_error(&error) {
                return Err(error);
            }
            return Ok(first);
        }
    };
    match review(corrected.clone()).await {
        Ok(value) => save(&corrected, Some(&value), None, true, Some(&first))?,
        Err(error) => {
            save(
                &corrected,
                None,
                Some(format!("re-review failed: {error:#}")),
                true,
                Some(&first),
            )?;
            if crate::runtime::llm::retryable_task_error(&error) {
                return Err(error);
            }
        }
    }
    Ok(corrected)
}

fn admit_reviewed_source(
    source: NonEmpty,
    diagnostic: Option<&readiness::CandidateReadiness>,
) -> Result<NonEmpty> {
    // Admission is the last boundary, so do not rely on the review receipt or
    // on which producer emitted the source.
    // The task-specific contract is checked by the caller before this helper;
    // readiness remains a separate public-review diagnostic.
    if let Some(diagnostic) = diagnostic {
        ensure!(
            diagnostic.source_sha256 == sha256(source.as_str().as_bytes())?,
            "candidate readiness/source mismatch; never use stale admission"
        );
        ensure!(
            !diagnostic.blocks_complete_candidate(),
            "candidate_incomplete: bound public review identifies missing essential output obligations; source retained in public-semantic-audit/public-semantic-review; source_sha256={}; repair authority remains separate",
            diagnostic.source_sha256
        );
    }
    Ok(source)
}

fn correction_predecessor(
    work: &std::path::Path,
    input: &GenerationInput<'_>,
    nlfp: &NonEmpty,
    source: &str,
) -> Result<PublicAuditReceipt> {
    PublicAuditReceipt::load(
        work,
        input.task,
        &Candidate {
            nlfp: nlfp.clone(),
            spec: NonEmpty::new(source)?,
        },
        Some(&json_sha256(&(input, nlfp))?),
    )
}

fn reviewed_source<'a>(
    repair: Option<(&'a Candidate, &Feedback)>,
    correction: Option<&SourceCorrection<'a>>,
) -> &'a str {
    match correction {
        Some(SourceCorrection::PublicReview { source, .. }) => source,
        None => repair.map_or("", |(candidate, _)| candidate.spec.as_str()),
    }
}

enum SourceCorrection<'a> {
    PublicReview {
        source_sha256: &'a str,
        source: &'a str,
        instruction: &'a str,
        review: &'a SemanticReview,
    },
}

impl BridgeAdapter {
    #[cfg(test)]
    async fn legacy_suggest_for_tests(
        &self,
        _scope: Scope<'_>,
        _phase: Phase,
        _task: &PublicTask,
        _candidate: &Candidate,
        _feedback: &Feedback,
    ) -> Result<NonEmpty> {
        Ok(n(NO_NEW_LESSON))
    }
    async fn ask<T: DeserializeOwned + Response>(
        &self,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
    ) -> Result<T> {
        self.ask_validated(role, operation, schema, data, T::validate)
            .await
    }
    async fn ask_validated<T: DeserializeOwned, F: FnMut(&T) -> Result<()>>(
        &self,
        role: &str,
        operation: &str,
        schema: &str,
        data: Value,
        mut validate: F,
    ) -> Result<T> {
        let (code, feedback) = match role {
            "candidate" | "repair" => (
                "invalid_specification",
                "Return complete Lean source and follow the supplied artifact schema, context bindings, and source safety rules.",
            ),
            "semantic_correction" => (
                "invalid_specification",
                "This is semantic recovery after a gate failure, not format-only recovery. Read semantic_recovery.original_source and semantic_recovery.gate_failure in the supplied context. Return the complete corrected Lean source, including def problem_spec; preserve the original predicate and change only the rejected semantic shape. Never return a fragment, reference, checker, label, or replacement artifact. The exact returned source is validated again before persistence.",
            ),
            "aggregate" => (
                "invalid_training_aggregate",
                "Use text read/edit tools and return only the resulting complete encoder/generator/decoder prompts.",
            ),
            "test_generation" | "fixed_test_generation" => (
                "invalid_test_proposals",
                "Return exactly the requested positive_inputs and negative_inputs, with type-correct argument tuples only. Never supply outputs or truth labels. Revise inputs rejected in previous_preparation.",
            ),
            _ => (
                "invalid_bridge_response",
                "Return the complete original schema with nonempty required text/explanation fields; preserve original semantics and constraints.",
            ),
        };
        self.runtime
            .ask_rig_validated(
                role,
                operation,
                schema,
                json!({"bridge_guidance": self.runtime.bridge_guidance(), "context": data}),
                |value| {
                    validate(value).map_err(|error| {
                        with_validation_feedback(error, ValidationFeedback::new(code, feedback))
                    })
                },
            )
            .await
    }
    #[cfg(test)]
    async fn review_source(
        &self,
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        source: &str,
        paper_protocol: bool,
    ) -> Result<ReviewedSemantic> {
        let data = semantic_review_data(
            input.task,
            nlfp,
            source,
            public_review_support(&self.runtime.project, &support(input.task))?,
        );
        let mut observation = finish_semantic_review(
            &data,
            self.runtime.ask_rig_with_system_prompt(
                self.runtime.reviewer_guidance(),
                "public_semantic_reviewer",
                REVIEW_OPERATION,
                REVIEW_SCHEMA,
                data.clone(),
                |review: &SemanticReview| {
                    review.validate()?;
                    ensure!(
                        review.findings.iter().all(|f| f.machine_witness.is_none()),
                        "model supplied machine evidence"
                    );
                    Ok(())
                },
            ),
        )
        .await?;
        if !paper_protocol && observation.validation_error.is_none() {
            check_review_witnesses(
                &mut observation.review,
                input.task,
                nlfp,
                source,
                |point| async move {
                    input
                        .task
                        .type_desc()?
                        .decode_point(&point.arguments, &point.output)?;
                    self.runtime
                        .point_truth_with_receipt_mode_typed(
                            &support(input.task),
                            source,
                            &point,
                            false,
                            None,
                            false,
                            Some(&input.task.type_desc()?),
                        )
                        .await
                },
            )
            .await;
            observation = ReviewedSemantic::bind(observation.review, &data);
        }
        Ok(observation)
    }
    #[cfg(test)]
    fn save_review_receipt(
        &self,
        context: (&PublicTask, &NonEmpty),
        source: &str,
        review: Option<&ReviewedSemantic>,
        failure: Option<String>,
        correction_attempted: bool,
        correction_source: Option<&str>,
        _paper_protocol: bool,
    ) -> Result<readiness::CandidateReadiness> {
        let (task, nlfp) = context;
        let source_sha256 = sha256(source.as_bytes())?;
        let public_sha256 = json_sha256(task)?;
        let nlfp_sha256 = sha256(nlfp.as_str().as_bytes())?;
        let mut data = json!({"schema":SEMANTIC_REVIEW_SCHEMA,"revision":REVISION,
            "source_sha256":source_sha256,"public_sha256":public_sha256,"nlfp_sha256":nlfp_sha256,
            "failure":failure,"correction_attempted":correction_attempted,
            "source":source,"nlfp":nlfp,"public_task":task,
            "artifact_contract":specification_artifact_contract(task),
            "scope":"public model review plus bounded candidate-behavior Lean evidence; no public semantic truth certified",
            "previous_source_sha256":correction_source.map(|s| sha256(s.as_bytes())).transpose()?});
        data.as_object_mut()
            .context("review receipt object")?
            .extend(
                semantic_review_receipt_fields(review)
                    .as_object()
                    .context("review observation object")?
                    .clone(),
            );
        let public_support = public_review_support(&self.runtime.project, &support(task));
        let support_error = public_support.as_ref().err().map(|e| format!("{e:#}"));
        let context =
            semantic_review_data(task, nlfp, source, public_support.unwrap_or(Value::Null));
        let readiness = readiness::candidate_readiness(
            &context,
            if support_error.is_none() {
                review
            } else {
                None
            },
        )?;
        ensure!(
            readiness.matches_context(&context)?,
            "readiness context mismatch"
        );
        data["candidate_readiness"] = serde_json::to_value(&readiness)?;
        data["candidate_admission"] = json!({"blocked_incomplete":readiness.blocks_complete_candidate(),"basis":"bound public review diagnosis; not a machine proof of public semantics"});
        data["candidate_readiness_support_error"] = json!(support_error);
        persist_semantic_review_receipt(&self.runtime.work, &data)?;
        ensure!(
            support_error.is_none() || review.is_none(),
            "readiness_context_unavailable: bound review context could not be reloaded; source and diagnostics retained, not admitted as complete"
        );
        Ok(readiness)
    }
    #[cfg(test)]
    async fn audited_source_with_review(
        &self,
        input: GenerationInput<'_>,
        nlfp: &NonEmpty,
        repair: Option<(&Candidate, &Feedback)>,
        paper_protocol: bool,
    ) -> Result<NonEmpty> {
        let input = &input;
        let first = self
            .audited_source(input, nlfp, repair, paper_protocol)
            .await?;
        let mut final_readiness = None;
        let mut essential_gaps = BTreeMap::new();
        let source = bounded_semantic_review(
            first,
            |source| async move {
                self.review_source(input, nlfp, source.as_str(), paper_protocol)
                    .await
            },
            |source, review| async move {
                self.audited_source_once(
                    input,
                    nlfp,
                    None,
                    Some(SourceCorrection::PublicReview {
                        source_sha256: &sha256(source.as_str().as_bytes())?,
                        source: source.as_str(),
                        instruction: review.correction_instruction(),
                        review: &review,
                    }),
                    paper_protocol,
                )
                .await
            },
            |source, review, failure, attempted, previous| {
                let diagnostic = self.save_review_receipt(
                    (input.task, nlfp),
                    source.as_str(),
                    review,
                    failure,
                    attempted,
                    previous.map(NonEmpty::as_str),
                    paper_protocol,
                )?;
                let diagnostic = readiness::retain_same_source_gap(
                    essential_gaps.get(&diagnostic.source_sha256),
                    diagnostic,
                );
                if diagnostic.blocks_complete_candidate() {
                    essential_gaps.insert(diagnostic.source_sha256.clone(), diagnostic.clone());
                }
                final_readiness = Some(diagnostic);
                Ok(())
            },
        )
        .await?;
        let source_hash = sha256(source.as_str().as_bytes())?;
        let diagnostic = essential_gaps
            .get(&source_hash)
            .or(final_readiness.as_ref());
        let decision = json!({"schema":"public-semantic-admission/v1","revision":REVISION,"source_sha256":source_hash,"public_sha256":json_sha256(input.task)?,"nlfp_sha256":sha256(nlfp.as_str().as_bytes())?,"candidate_readiness":diagnostic,"blocked_incomplete":diagnostic.is_some_and(readiness::CandidateReadiness::blocks_complete_candidate),"scope":"final source-bound public review admission, not semantic proof"});
        crate::runtime::circuit::atomic_json(
            &self
                .runtime
                .work
                .join("public-semantic-admission")
                .join(&source_hash)
                .join(format!("{}.json", json_sha256(&decision)?)),
            &decision,
        )?;
        admit_reviewed_source(source, diagnostic)
    }
    async fn audited_source(
        &self,
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        repair: Option<(&Candidate, &Feedback)>,
        paper_protocol: bool,
    ) -> Result<NonEmpty> {
        self.audited_source_once(input, nlfp, repair, None, paper_protocol)
            .await
    }
    async fn audited_source_once(
        &self,
        input: &GenerationInput<'_>,
        nlfp: &NonEmpty,
        repair: Option<(&Candidate, &Feedback)>,
        correction: Option<SourceCorrection<'_>>,
        _paper_protocol: bool,
    ) -> Result<NonEmpty> {
        let context_hash = json_sha256(&(&input, nlfp))?;
        ensure!(
            repair.is_none() || correction.is_none(),
            "compile repair and semantic correction are separate authorities"
        );
        let current_source = reviewed_source(repair, correction.as_ref());
        let public_correction = if let Some(SourceCorrection::PublicReview {
            source_sha256,
            source,
            review,
            ..
        }) = correction.as_ref()
        {
            ensure!(
                *source_sha256 == sha256(source.as_bytes())?,
                "stale reviewed source hash"
            );
            Some(PublicCorrectionAuthority {
                review: (*review).clone(),
                public_support: public_review_support(&self.runtime.project, &support(input.task))?,
            })
        } else {
            None
        };
        let previous = if correction.is_some() {
            // Review targets the just-emitted source, including a compile repair
            // result. The older compile input is never its correction parent.
            Some(correction_predecessor(
                &self.runtime.work,
                input,
                nlfp,
                current_source,
            )?)
        } else {
            repair
                .map(|(candidate, _)| {
                    PublicAuditReceipt::load(
                        &self.runtime.work,
                        input.task,
                        candidate,
                        Some(&context_hash),
                    )
                })
                .transpose()?
        };
        if let Some(authority) = &public_correction {
            authority.validate(
                input.task,
                nlfp,
                previous
                    .as_ref()
                    .context("missing correction source receipt")?,
            )?;
        }
        let (role, operation) = if correction.is_some() {
            ("semantic_correction", REVIEW_CORRECTION_OPERATION)
        } else if repair.is_some() {
            ("repair", REPAIR_OPERATION)
        } else {
            ("candidate", CANDIDATE_OPERATION)
        };
        // Alignment/canonical judgments are not repair authority and are never
        // copied into this public request or the public sidecar.
        let schema = SPEC_SCHEMA;
        let nlfp_format =
            super::common::PromptLibrary::new(&self.runtime.project).load("rust_nlfp_advisory")?;
        let compiler_diagnostic = repair.and_then(|(_, feedback)| match &feedback.compilation {
            Evidence::Fail { evidence, .. } => Some(evidence.as_str().to_owned()),
            _ => None,
        });
        let request = crate::agents::nlfp_decoder::Input {
            action: if repair.is_some() {
                crate::agents::nlfp_decoder::Action::CompileRepair
            } else {
                crate::agents::nlfp_decoder::Action::Generate
            },
            task: crate::agents::context::TaskInstanceInput {
                public: input.task.clone(),
                type_desc: None,
            },
            prompt_bundle: crate::agents::context::PromptBundleInput {
                prompts: input.prompts.clone(),
                available_skills: input.skills.to_vec(),
                selection_limit: input.skills.len().min(5),
            },
            plan: crate::agents::context::PlanInput {
                nlfp: nlfp.as_str().to_owned(),
                format: nlfp_format,
            },
            lean: crate::agents::nlfp_decoder::LeanInput {
                previous_source: repair.map(|(candidate, _)| candidate.spec.as_str().to_owned()),
                compiler_diagnostic,
            },
            constraints: crate::agents::nlfp_decoder::LeanConstraints {
                artifact: serde_json::from_value(specification_artifact_contract(input.task))?,
                public_support: support(input.task),
            },
        };
        let r: SourceResponse = self
            .ask_validated(
                role,
                operation,
                schema,
                serde_json::to_value(request)?,
                move |response| {
                    SourceResponse::validate_core(response)?;
                    validate_final_candidate_source(&response.source)
                },
            )
            .await?;
        let receipt = PublicAuditReceipt::from_response_with_authority(
            input,
            nlfp,
            r,
            previous.as_ref(),
            public_correction,
        )?;
        // Revalidate the exact bytes that will become the candidate. This is
        // intentionally redundant with response validation: it closes the
        // invariant across all source-producing paths before persistence.
        validate_final_candidate_source(&receipt.source)?;
        let candidate = Candidate {
            nlfp: nlfp.clone(),
            spec: NonEmpty::new(receipt.source.clone())?,
        };
        receipt.save(&self.runtime.work, input.task, &candidate)?;
        if let Some(previous) = &previous {
            persist_repair_attempt(&self.runtime.work, previous, &receipt)?;
        }
        Ok(candidate.spec)
    }
    async fn feedback(
        &self,
        task: &PublicTask,
        candidate: &str,
        tests: &[TestCase],
        reference: Option<&str>,
        model: bool,
        dummy: bool,
    ) -> Result<Evidence> {
        self.point_feedback(task, candidate, tests, reference, model, None, dummy)
            .await
    }

    async fn point_feedback(
        &self,
        task: &PublicTask,
        candidate: &str,
        tests: &[TestCase],
        reference: Option<&str>,
        model: bool,
        training: Option<LearningBinding>,
        dummy: bool,
    ) -> Result<Evidence> {
        if tests.is_empty() {
            return Ok(unknown("no testcase coverage"));
        }
        let training = training.as_ref();
        let mut checked_cases = vec![];
        let mut unresolved_cases = vec![];
        let mut disagreements = vec![];
        let outcomes = feedback_cases(tests.len(), |index| async move {
            let case = &tests[index];
            self.feedback_case(task, candidate, case, reference, model, training, dummy)
                .await
                .with_context(|| format!("feedback case {} (index {index})", case.id.as_str()))
        })
        .await;
        let mut errors = Vec::new();
        for outcome in outcomes {
            match outcome {
                Ok(FeedbackCase::Checked(case)) => checked_cases.push(case),
                Ok(FeedbackCase::Unresolved(case)) => unresolved_cases.push(case),
                Ok(FeedbackCase::Disagreement(case)) => disagreements.push(case),
                Err(error) => errors.push(error),
            }
        }
        let error_messages = errors
            .iter()
            .map(|error| format!("{error:#}"))
            .collect::<Vec<_>>();
        if !errors.is_empty() && training.is_some() && !disagreements.is_empty() {
            // Exact disagreements survive sibling checker errors. Keep both in
            // the evaluator receipt without making the errors training evidence.
            let transcript = json!({"errors":error_messages,"checked":checked_cases,
                "unresolved":unresolved_cases,"disagreements":disagreements});
            return point_failure(&transcript);
        }
        if !errors.is_empty() && errors.iter().all(crate::runtime::llm::retryable_task_error) {
            self.runtime.llm.circuit().check().await?;
            return Err(errors.remove(0));
        }
        ensure!(
            errors.is_empty(),
            "testcase feedback infrastructure errors; all cases drained; per-case audit: {}",
            json!({"errors":error_messages,"checked":checked_cases,
                "unresolved":unresolved_cases,"disagreements":disagreements})
        );
        feedback_result_with_metric(checked_cases, unresolved_cases, disagreements, model)
    }

    async fn feedback_case(
        &self,
        task: &PublicTask,
        candidate: &str,
        case: &TestCase,
        reference: Option<&str>,
        model: bool,
        training: Option<&LearningBinding>,
        dummy: bool,
    ) -> Result<FeedbackCase> {
        let point: Point = serde_json::from_str(case.input_output.as_str())?;
        if let Err(error) = task
            .type_desc()?
            .decode_point(&point.arguments, &point.output)
        {
            return Ok(FeedbackCase::Unresolved(json!({
                "case_id":case.id,"reason":format!("typed task value rejected: {error:#}")
            })));
        }
        let reference_receipt = if let Some(reference) = reference {
            let outcome = self
                .runtime
                .point_truth_with_receipt_mode_typed(
                    &support(task),
                    reference,
                    &point,
                    model,
                    dummy.then_some(case.positive),
                    true,
                    Some(&task.type_desc()?),
                )
                .await?;
            match outcome.proven {
                Some((truth, check)) if truth == case.positive => {
                    Some(json!({"checked":check.artifact,"point_audit":outcome.audit_receipt}))
                }
                Some((truth, check)) => {
                    return Ok(FeedbackCase::Unresolved(json!({
                        "case_id":case.id,
                        "reason":"reference proof contradicts the proposed label",
                        "proposed":case.positive,
                        "proved":truth,
                        "checked":check.artifact,
                        "point_audit":outcome.audit_receipt,
                    })));
                }
                None => {
                    return Ok(FeedbackCase::Unresolved(json!({
                        "case_id":case.id,
                        "reason":"reference testcase label not proved",
                        "point_audit":outcome.audit_receipt,
                    })));
                }
            }
        } else {
            None
        };
        let outcome = self
            .runtime
            .point_truth_with_receipt_mode_typed(
                &support(task),
                candidate,
                &point,
                model,
                dummy.then_some(case.positive),
                true,
                Some(&task.type_desc()?),
            )
            .await
            .with_context(|| {
                format!("candidate point proof; reference receipt: {reference_receipt:?}")
            })?;
        match outcome.proven {
            Some((truth, check)) if truth == case.positive => Ok(FeedbackCase::Checked(json!({
                "case_id":case.id,
                "expected":case.positive,
                "candidate_checked":check.artifact,
                "candidate_point_audit":outcome.audit_receipt,
                "reference":reference_receipt,
            }))),
            Some((truth, check)) => {
                let native_decide = check.native;
                let disagreement = point_disagreement(
                    case,
                    &point,
                    truth,
                    check,
                    &outcome.audit_receipt,
                    reference_receipt,
                );
                match (disagreement, training) {
                    (FeedbackCase::Disagreement(mut row), Some(binding)) => {
                        row["training_point"] = serde_json::to_value(CheckedTrainingPoint::new(
                            binding.clone(),
                            point,
                            case.positive,
                            truth,
                            native_decide,
                        )?)?;
                        Ok(FeedbackCase::Disagreement(row))
                    }
                    (other, _) => Ok(other),
                }
            }
            None => Ok(FeedbackCase::Unresolved(json!({
                "case_id":case.id,
                "reason":"candidate point proof unresolved; failed search is not FALSE",
                "candidate_point_audit":outcome.audit_receipt,
                "reference":reference_receipt,
            }))),
        }
    }
}
impl Backend for BridgeAdapter {
    fn identity(&self) -> &str {
        REVISION
    }
    fn retryable_task_error(&self, error: &anyhow::Error) -> bool {
        crate::runtime::llm::retryable_task_error(error)
    }
    async fn reconstruct(
        &self,
        _scope: Scope<'_>,
        input: ReconstructionInput<'_>,
    ) -> Result<NonEmpty> {
        let nlfp_format =
            super::common::PromptLibrary::new(&self.runtime.project).load("rust_nlfp_advisory")?;
        let request = crate::agents::nlfp_encoder::Input {
            task: crate::agents::context::TaskInstanceInput {
                public: input.task.clone(),
                type_desc: None,
            },
            prompt_bundle: crate::agents::context::PromptBundleInput {
                prompts: input.prompts.clone(),
                available_skills: vec![],
                selection_limit: 0,
            },
            lean: crate::agents::nlfp_encoder::TrainingLeanInput {
                reference_specification: input.reference_spec.to_owned(),
                dependencies: serde_json::from_value(reference_context(
                    &self.runtime.project,
                    &support(input.task),
                    input.reference_spec,
                )?)?,
            },
            nlfp_format,
        };
        let r: Text = self
            .ask(
                "reconstruction",
                "reconstruct a complete paper-style natural-language formalization plan",
                "{\"text\":\"complete structured NLFP\"}",
                serde_json::to_value(request)?,
            )
            .await?;
        // NLFP is an advisory structured format; semantic/Lean evidence is
        // checked downstream rather than rejecting an equivalent presentation.
        NonEmpty::new(r.text)
    }
    async fn encode(&self, scope: Scope<'_>, input: GenerationInput<'_>) -> Result<NonEmpty> {
        let nlfp_format =
            super::common::PromptLibrary::new(&self.runtime.project).load("rust_nlfp_advisory")?;
        let r: Text = self
            .ask(
                "encode",
                "encode public NL as a complete paper-style natural-language formalization plan",
                "{\"text\":\"NLFP\"}",
                serde_json::to_value(crate::agents::nlfp_generator::Input {
                    task: crate::agents::context::TaskInstanceInput {
                        public: input.task.clone(),
                        type_desc: None,
                    },
                    prompt_bundle: crate::agents::context::PromptBundleInput {
                        prompts: input.prompts.clone(),
                        available_skills: input.skills.to_vec(),
                        selection_limit: scope.config.budgets.selected_skills,
                    },
                    nlfp_format,
                })?,
            )
            .await?;
        // NLFP is an advisory structured format; semantic/Lean evidence is
        // checked downstream rather than rejecting an equivalent presentation.
        NonEmpty::new(r.text)
    }
    async fn decode(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        prompts: &Prompts,
        nlfp: &NonEmpty,
    ) -> Result<NonEmpty> {
        self.decode_with_skills(
            scope,
            GenerationInput {
                task,
                prompts,
                skills: &[],
            },
            nlfp,
        )
        .await
    }
    async fn decode_with_skills(
        &self,
        scope: Scope<'_>,
        input: GenerationInput<'_>,
        nlfp: &NonEmpty,
    ) -> Result<NonEmpty> {
        self.audited_source(&input, nlfp, None, scope.config.paper_protocol)
            .await
    }
    async fn training_tests(
        &self,
        _scope: Scope<'_>,
        _task: &PublicTask,
        _candidate: &Candidate,
    ) -> Result<Vec<TestCase>> {
        anyhow::bail!("training tests require the canonical Python program")
    }
    async fn training_tests_with_canonical(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
        canonical_python: Option<&str>,
    ) -> Result<Vec<TestCase>> {
        let source = canonical_python.context("training tests require canonical Python source")?;
        let task_type = task.type_desc()?;
        let polarity_contract = super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_test_proposals")?;
        let r: InputProposals = self.ask_validated(
            "test_generation",
            "propose only type-correct test inputs; outputs are computed by the canonical Python program",
            "{\"positive_inputs\":[[0]],\"negative_inputs\":[[0]]}",
            json!({"task":{"public":task,"type_desc":task_type},"counts":{"positive":scope.config.training_positive,"negative":scope.config.training_negative},"context":{"kind":"training","data":{"candidate":candidate}},"instructions":polarity_contract}),
            |value: &InputProposals| value.validate_for(&task_type, scope.config.training_positive, scope.config.training_negative),
        ).await?;
        let inputs = r
            .positive_inputs
            .into_iter()
            .map(|args| (true, args))
            .chain(r.negative_inputs.into_iter().map(|args| (false, args)))
            .collect::<Vec<_>>();
        let mut cases = Vec::with_capacity(inputs.len());
        for (i, (positive, arguments)) in inputs.into_iter().enumerate() {
            let expected = super::canonical_python::evaluate_typed(
                &self.runtime.project,
                source,
                &arguments,
                &task_type,
                scope.config.budgets.request_timeout_seconds,
            )
            .await?;
            let output = if positive {
                expected.to_python()
            } else {
                crate::interop::mutation::mutate_output(&task_type, &expected)?
                    .context("output type has no distinct negative value")?
            };
            let point = Point { arguments, output };
            task_type.decode_point(&point.arguments, &point.output)?;
            cases.push(TestCase {
                id: n(format!("train-{i}")),
                positive,
                input_output: n(serde_json::to_string(&point)?),
            });
        }
        Ok(cases)
    }
    async fn alignment(&self, _: Scope<'_>, input: &AlignmentInput<'_>) -> Result<Evidence> {
        let intent_contract = super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_intent_alignment")?;
        let data = json!({"stage":"training","task":{"public":input.task},"lean":{"candidate_specification":input.candidate.spec,"reference_specification":input.reference_spec,"dependencies":reference_context(&self.runtime.project, &support(input.task), input.reference_spec)?},"canonical_program":input.reference_program,"instructions":intent_contract});
        let judgment: crate::metrics::llm_as_judgement::Output = self
            .ask(
                "training_alignment",
                "judge agreement with intended behavior using public task and reference program",
                "{\"equivalent\":true|false|null,\"explanation\":\"...\"}",
                data.clone(),
            )
            .await?;
        Ok(judgment.into_evidence())
    }
    async fn compile(
        &self,
        _: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
    ) -> Result<Evidence> {
        let audit = PublicAuditReceipt::load(&self.runtime.work, task, candidate, None)?;
        Runtime::safe_source(candidate.spec.as_str())?;
        let c = self
            .runtime
            .check(
                &support(task),
                candidate.spec.as_str(),
                &declaration_check(task.signature())?,
                false,
            )
            .await?;
        // This is the existing exact Check, not an extra Lean invocation. Only
        // compiler readiness is recorded here; it does not certify the audit.
        persist_compiler_readiness(&self.runtime.work, &audit, &c)?;
        Ok(compilation_evidence(c))
    }

    async fn computable_feedback(
        &self,
        scope: Scope<'_>,
        input: &ComputableInput<'_>,
    ) -> Result<Evidence> {
        self.point_feedback(
            input.task,
            input.candidate.spec.as_str(),
            input.tests,
            Some(input.reference_spec),
            false,
            Some(LearningBinding::new(input.task, input.candidate)?),
            scope.config.paper_protocol,
        )
        .await
    }
    async fn paper_python_feedback(&self, input: &EvaluationInput<'_>) -> Result<Evidence> {
        if let Some(fixed) = input.fixed {
            if let Err(error) = typed_fixed_values(input.task, fixed) {
                return Ok(unknown(&format!(
                    "typed fixed values unavailable: {error:#}"
                )));
            }
        }
        input
            .reference
            .canonical_python()
            .context("paper protocol requires canonical Python source")?;
        let prompt = super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_python_checker")?;
        let checker_key = json_sha256(&(input.task.id(), input.candidate.as_str()))?;
        let checker_path = self
            .runtime
            .work
            .join("paper-python-checkers")
            .join(format!("{checker_key}.py"));
        let checker_source = match std::fs::read_to_string(&checker_path) {
            Ok(source) if source.contains("spec_to_python") => source,
            _ => {
                let generated: PythonChecker = self.ask_validated(
                    "python_checker",
                    "translate the candidate Lean specification into the paper protocol Python checker",
                    "{\"source\":\"def spec_to_python(inputs, output): ...\"}",
                    json!({
                        "task": {"public":input.task},
                        "lean": {"candidate_specification":input.candidate},
                        "instructions": prompt,
                    }),
                    |value: &PythonChecker| {
                        ensure!(value.source.contains("spec_to_python"), "checker source must define spec_to_python");
                        ensure!(value.source.len() <= 64 * 1024, "checker source is too large");
                        Ok(())
                    },
                ).await?;
                if let Some(parent) = checker_path.parent() {
                    std::fs::create_dir_all(parent)?;
                }
                std::fs::write(&checker_path, &generated.source)?;
                generated.source
            }
        };
        let Some(fixed) = input.fixed else {
            return Ok(unknown(
                "paper Python evaluation has no fixed testcase suite",
            ));
        };
        let mut checked = Vec::new();
        let mut unresolved = Vec::new();
        let mut mismatch = None;
        let desc = input.task.type_desc()?;
        for case in &fixed.cases {
            let point: Point = serde_json::from_str(case.case.input_output.as_str())
                .with_context(|| format!("invalid fixed testcase {:?}", case.case.id))?;
            let (arguments, output) = desc.decode_point(&point.arguments, &point.output)?;
            let arguments = arguments
                .iter()
                .map(crate::interop::TypedValue::to_python)
                .collect::<Vec<_>>();
            let case_result = super::canonical_python::evaluate_checker_interop(
                &self.runtime.project,
                &checker_source,
                &arguments,
                &output.to_python(),
                30,
                &desc,
            )
            .await;
            match case_result {
                Ok(accepted) if accepted == case.case.positive => checked.push(json!({
                    "case_id": case.case.id,
                    "positive": case.case.positive,
                    "accepted": accepted,
                    "status": "pass",
                })),
                Ok(accepted) => {
                    mismatch = Some(json!({
                        "case_id": case.case.id,
                        "accepted": accepted,
                        "expected": case.case.positive,
                    }));
                    break;
                }
                Err(error) => unresolved.push(json!({
                    "case_id": case.case.id,
                    "positive": case.case.positive,
                    "status": "unknown",
                    "error": format!("{error:#}"),
                })),
            }
        }
        let metric = crate::metrics::python_validation::Output::from_legacy(
            input.task.id(),
            checked,
            unresolved,
            mismatch,
            serde_json::to_string(&json!({"checker": checker_source}))?,
        );
        Ok(metric.into_evidence())
    }

    async fn aggregate(
        &self,
        scope: Scope<'_>,
        phase: Phase,
        bundle: &Bundle,
        records: &[TrainingRecord],
    ) -> Result<Aggregate> {
        if !self.runtime.guidance_arm.learns()
            || (!scope.config.paper_protocol
                && !records.iter().any(|record| {
                    record
                        .feedback
                        .as_ref()
                        .is_some_and(|f| !failed_learning_channels(f).is_empty())
                }))
        {
            return Ok(Aggregate {
                prompts: bundle.prompts.clone(),
                skill_updates: vec![],
            });
        }
        let aggregation_contract = super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_aggregate")?;
        let feedback = crate::agents::prompt_refinement::RoundFeedback::from_records(
            records,
            scope.config.paper_protocol && scope.config.condition != Condition::NoReconstruction,
            phase,
            &scope.config.budgets,
            aggregation_contract,
        );
        let update: crate::agents::prompt_refinement::Output = self.ask_validated(
            "aggregate",
            "reflect once on both training paths for the frozen round; use read_current_text and edit tools to revise E/G/D prompts",
            "{\"prompts\":{\"encoder\":\"...\",\"generator\":\"...\",\"decoder\":\"...\"}}",
            serde_json::to_value(crate::agents::prompt_refinement::Input {
                prompts: bundle.prompts.clone(), feedback,
            })?,
            |value: &crate::agents::prompt_refinement::Output| validate_aggregate(
                &Aggregate { prompts: value.prompts.clone(), skill_updates: vec![] },
                bundle,
                &scope.config.budgets,
            ),
        ).await?;
        Ok(Aggregate {
            prompts: update.prompts,
            skill_updates: vec![],
        })
    }
    async fn repair(
        &self,
        scope: Scope<'_>,
        input: GenerationInput<'_>,
        candidate: &Candidate,
        feedback: &Feedback,
    ) -> Result<Candidate> {
        validate_repair_feedback(feedback)?;
        let spec = self
            .audited_source(
                &input,
                &candidate.nlfp,
                Some((candidate, feedback)),
                scope.config.paper_protocol,
            )
            .await?;
        Ok(Candidate {
            nlfp: candidate.nlfp.clone(),
            spec,
        })
    }
    async fn public_test_feedback(
        &self,
        scope: Scope<'_>,
        task: &PublicTask,
        candidate: &Candidate,
        tests: &[TestCase],
    ) -> Result<Evidence> {
        self.feedback(
            task,
            candidate.spec.as_str(),
            tests,
            None,
            !self.fast,
            scope.config.paper_protocol,
        )
        .await
    }
}
impl Evaluator for BridgeAdapter {
    fn identity(&self) -> &str {
        if self.fast {
            "rust-native-bridge/fast-deterministic-v1"
        } else {
            REVISION
        }
    }
    fn retryable_task_error(&self, error: &anyhow::Error) -> bool {
        crate::runtime::llm::retryable_task_error(error)
    }
    async fn prepare_fixed(
        &self,
        config: &Config,
        task: &PublicTask,
        reference: &Reference,
        attempt: usize,
        last: Option<&str>,
    ) -> Result<FixedInputs> {
        self.runtime.llm.circuit().check().await?;
        let previous = previous_preparation(last);
        let imports = support(task);
        let reference_source = reference.formal_spec();
        let mut cases: Vec<ValidatedCase> = Vec::new();
        let mut carried = Vec::new();
        for entry in previous["checked_proposals"]
            .as_array()
            .into_iter()
            .flatten()
        {
            let positive = entry["proposed_positive"]
                .as_bool()
                .context("invalid carried polarity")?;
            // Keep recovery within the paper slot contract. In particular, a
            // checked negative remains carried when the positive slot failed;
            // excess historical proposals must not turn exact counts into an
            // admission error.
            let carried_count = cases.iter().filter(|c| c.case.positive == positive).count();
            let target = if positive {
                config.fixed_positive
            } else {
                config.fixed_negative
            };
            if carried_count >= target {
                continue;
            }
            let point: Point = serde_json::from_value(entry["point"].clone())?;
            let Some((checked, receipt)) = self.runtime.checked_point_receipt_typed(
                &imports,
                reference_source,
                &point,
                positive,
                config.paper_protocol,
                Some(&task.type_desc()?),
            )?
            else {
                continue;
            };
            let input_output = n(serde_json::to_string(&point)?);
            if cases
                .iter()
                .any(|existing: &ValidatedCase| existing.case.input_output == input_output)
            {
                continue;
            }
            carried.push(
                json!({"point":point,"proposed_positive":positive,"point_audit_receipt":receipt}),
            );
            cases.push(ValidatedCase {
                case: TestCase {
                    id: n(format!("fixed-carried-{}", cases.len())),
                    positive,
                    input_output,
                },
                validation: passed(checked),
            });
        }
        let positive_needed = config
            .fixed_positive
            .saturating_sub(cases.iter().filter(|c| c.case.positive).count());
        let negative_needed = config
            .fixed_negative
            .saturating_sub(cases.iter().filter(|c| !c.case.positive).count());
        let polarity_contract = super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_test_proposals")?;
        let task_type = task.type_desc()?;
        let proposal_input = crate::agents::test_input_generator::Input {
            task: crate::agents::context::TaskInstanceInput {
                public: task.clone(),
                type_desc: Some(task_type.clone()),
            },
            counts: crate::agents::context::InputCounts {
                positive: positive_needed,
                negative: negative_needed,
            },
            context: crate::agents::test_input_generator::ProposalContext::Fixed {
                reference_specification: reference.formal_spec().to_owned(),
                dependencies: serde_json::from_value(reference_context(
                    &self.runtime.project,
                    &support(task),
                    reference.formal_spec(),
                )?)?,
                attempt,
                previous_preparation:
                    crate::agents::test_input_generator::PreparationFeedback::from_machine_record(
                        &previous,
                    ),
            },
            instructions: format!(
                "{}\nUse rejected typed inputs to choose fresh inputs. A zero count requires an empty array. Outputs and polarity are checked independently.",
                polarity_contract
            ),
        };
        let proposed: Result<InputProposals> = self.ask_validated(
            "fixed_test_generation",
            "propose only typed fixed test inputs; the canonical Python program computes all outputs",
            "{\"positive_inputs\":[[0]],\"negative_inputs\":[[0]]}",
            serde_json::to_value(proposal_input)?,
            |value: &InputProposals| {
                value.validate_for(&task_type, positive_needed, negative_needed)?;
                value.reject_repeated(&previous)
            },
        ).await;
        let r = proposed.map_err(|error| {
            let diagnostic = preparation_failure(
                &json!({"attempt":attempt,"artifact":null,"cases":[]}),
                &previous,
                &format!("proposal generation failed: {error:#}"),
            );
            if crate::runtime::llm::retryable_task_error(&error) {
                error.context(diagnostic.to_string())
            } else {
                diagnostic
            }
        })?;
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let diagnostic = self
            .runtime
            .work
            .join("fixed-preparation-diagnostics")
            .join(format!(
                "preparation-{}-{}-{}.json",
                std::process::id(),
                crate::runtime::circuit::now_ms(),
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
        let input_proposals: Vec<_> = r
            .positive_inputs
            .into_iter()
            .map(|args| (true, args))
            .chain(r.negative_inputs.into_iter().map(|args| (false, args)))
            .collect();
        let source = reference
            .canonical_python()
            .context("fixed preparation requires canonical Python source")?;
        let mut proposals = Vec::with_capacity(input_proposals.len());
        for (positive, arguments) in input_proposals {
            let expected = super::canonical_python::evaluate_typed(
                &self.runtime.project,
                source,
                &arguments,
                &task_type,
                config.budgets.request_timeout_seconds,
            )
            .await?;
            let output = if positive {
                expected.to_python()
            } else {
                crate::interop::mutation::mutate_output(&task_type, &expected)?
                    .context("output type has no distinct negative value")?
            };
            proposals.push((positive, Point { arguments, output }));
        }
        let mut audit = json!({"schema":"rust-native-fixed-preparation/v1", "task_id":task.id(),
            "attempt":attempt,"status":"checking", "artifact":diagnostic,
            "previous_diagnostic":previous["diagnostic_artifact"],"carried_checked":carried,
            "point_audit_directory":self.runtime.work,"cases":proposals.iter().map(|(positive,point)|
                json!({"point":point,"proposed_positive":positive,"reference_evidence":{"status":"not_attempted","reason":"pending reference check"}})).collect::<Vec<_>>()});
        // Freeze structured proposals before any proof. Even rejected suites and
        // interrupted/error checks retain this independent audit, not model text.
        crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
        for (i, (positive, proposed_point)) in proposals.into_iter().enumerate() {
            let mut point = proposed_point;
            // Model proposals and canonical Python both commonly spell a
            // Python tuple as `[a, b]`.  Convert before any equality check or
            // Lean receipt, otherwise the generated theorem is ill-typed even
            // though the numeric values are correct.
            task.type_desc()?
                .decode_point(&point.arguments, &point.output)
                .with_context(|| format!("proposed fixed point {i} for {}", task.id()))?;
            if config.paper_protocol {
                let source = reference
                    .canonical_python()
                    .context("paper protocol requires canonical Python source")?;
                let desc = task.type_desc()?;
                let expected = super::canonical_python::evaluate_typed(
                    &self.runtime.project,
                    source,
                    &point.arguments,
                    &desc,
                    config.budgets.request_timeout_seconds,
                )
                .await
                .with_context(|| format!("canonical Python testcase {} for {}", i, task.id()))?;
                let expected = expected.to_python();
                if positive {
                    point.output = expected.clone();
                } else {
                    let (_, proposed) = desc.decode_point(&point.arguments, &point.output)?;
                    ensure!(
                        proposed.to_python() != expected,
                        "negative proposal output equals canonical Python output"
                    );
                }
                task.type_desc()?
                    .decode_point(&point.arguments, &expected)
                    .with_context(|| format!("canonical Python output {i} for {}", task.id()))?;
                audit["cases"][i]["canonical_python_output"] = expected;
                audit["cases"][i]["canonical_python_status"] = json!("checked");
                audit["cases"][i]["point_after_canonical_oracle"] = json!(&point);
                crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
            }
            let already_admitted = cases.iter().filter(|c| c.case.positive == positive).count();
            let target = if positive {
                config.fixed_positive
            } else {
                config.fixed_negative
            };
            if already_admitted >= target {
                audit["cases"][i]["reference_evidence"] = json!({
                    "status": "not_needed",
                    "reason": "paper polarity slot already filled"
                });
                crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
                continue;
            }
            let result = self
                .runtime
                .point_truth_with_receipt_mode_typed(
                    &imports,
                    reference.formal_spec(),
                    &point,
                    !self.fast,
                    config.paper_protocol.then_some(positive),
                    true,
                    Some(&task.type_desc()?),
                )
                .await;
            let validation = match result {
                Ok(result) => {
                    let truth = result.proven.as_ref().map(|(truth, _)| *truth);
                    audit["cases"][i]["reference_truth"] = json!(truth);
                    audit["cases"][i]["reference_status"] = json!(match truth {
                        Some(truth) if truth == positive => "proved_matching",
                        Some(_) => "proved_opposite",
                        None => "unknown",
                    });
                    audit["cases"][i]["point_audit_receipt"] =
                        serde_json::to_value(&result.audit_receipt)?;
                    // Keep the exact link before label admission, including for
                    // UNKNOWN and proved polarity opposite to the proposal.
                    crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
                    fixed_label_evidence(
                        result.proven,
                        positive,
                        &diagnostic,
                        &result.audit_receipt,
                    )
                }
                Err(error) => {
                    let compile_error = error.is::<crate::method::workflow::ProofCompileError>();
                    audit["status"] = json!(if compile_error {
                        "proof_compile_error"
                    } else {
                        "reference_check_error"
                    });
                    audit["cases"][i]["reference_evidence"] =
                        serde_json::to_value(Evidence::InfrastructureError {
                            reason: n(format!(
                                "reference check failed; preparation diagnostics: {}",
                                diagnostic.display()
                            )),
                        })?;
                    crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
                    if compile_error {
                        return Err(error.context(format!(
                            "fixed preparation diagnostics: {}",
                            diagnostic.display()
                        )));
                    }
                    let failure = preparation_failure(&audit, &previous, &format!("{error:#}"));
                    if crate::runtime::llm::retryable_task_error(&error) {
                        return Err(error.context(failure.to_string()));
                    }
                    return Err(failure);
                }
            };
            audit["cases"][i]["reference_evidence"] = serde_json::to_value(&validation)?;
            crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
            if !matches!(validation, Evidence::Pass { .. }) {
                continue;
            }
            let input_output = n(serde_json::to_string(&point)?);
            if cases
                .iter()
                .any(|existing| existing.case.input_output == input_output)
            {
                continue;
            }
            cases.push(ValidatedCase {
                case: TestCase {
                    id: n(format!("fixed-{i}")),
                    positive,
                    input_output,
                },
                validation,
            });
        }
        // Diagnostic validity is deliberately separate from admission: callers
        // may reject FixedInputs and must not delete these proposed labels.
        let fixed = FixedInputs { cases };
        let admission = fixed.validate(config);
        audit["status"] = json!(if admission.is_ok() {
            "reference_validated"
        } else {
            "unavailable"
        });
        crate::runtime::circuit::atomic_json(&diagnostic, &audit)?;
        if let Err(error) = admission {
            return Err(preparation_failure(
                &audit,
                &previous,
                &format!("{error:#}"),
            ));
        }
        Ok(fixed)
    }
    async fn evaluate(
        &self,
        scope: Scope<'_>,
        channel: Channel,
        input: EvaluationInput<'_>,
    ) -> Result<Evidence> {
        if channel != Channel::Alignment {
            if let Some(fixed) = input.fixed {
                if let Err(error) = typed_fixed_values(input.task, fixed) {
                    return Ok(unknown(&format!(
                        "typed fixed values unavailable: {error:#}"
                    )));
                }
            }
        }
        match channel {
            Channel::Proof if self.fast => Ok(Evidence::NotAttempted {
                reason: n("finite proof channel disabled for fast iteration"),
            }),
            Channel::Alignment => {
                let intent_contract = super::common::PromptLibrary::new(&self.runtime.project)
                    .load("rust_bridge_intent_alignment")?;
                let data = json!({"stage":"independent_evaluation","task":{"public":input.task},"lean":{"candidate_specification":input.candidate,"reference_specification":input.reference.formal_spec(),"dependencies":reference_context(&self.runtime.project, &support(input.task), input.reference.formal_spec())?},"canonical_program":input.reference.canonical_python(),"instructions":intent_contract});
                let judgment: crate::metrics::llm_as_judgement::Output = self
                    .ask(
                        "independent_judge",
                        "judge final specification against intended behavior with ground-truth Lean and reference program",
                        "{\"equivalent\":true|false|null,\"explanation\":\"...\"}",
                        data,
                    )
                    .await?;
                Ok(judgment.into_evidence())
            }
            Channel::Computable if scope.config.paper_protocol => {
                self.paper_python_feedback(&input).await
            }
            Channel::Computable | Channel::Proof => {
                let Some(fixed) = input.fixed else {
                    return Ok(unknown(
                        "independent fixed tests unavailable; full denominator retained",
                    ));
                };
                self.feedback(
                    input.task,
                    input.candidate.as_str(),
                    &fixed
                        .cases
                        .iter()
                        .map(|c| c.case.clone())
                        .collect::<Vec<_>>(),
                    (!scope.config.paper_protocol).then_some(input.reference.formal_spec()),
                    channel == Channel::Proof,
                    scope.config.paper_protocol,
                )
                .await
            }
        }
    }
}
