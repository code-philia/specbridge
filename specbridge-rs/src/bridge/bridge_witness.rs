//! Candidate behavior evidence, independent of public semantic authority.
use super::*;

/// Global method budget per review, shared across every finding. A check may
/// search both polarities using the runtime's bounded deterministic tactics.
pub(super) const MAX_WITNESS_CHECKS_PER_REVIEW: usize = 1;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum EvidenceMode {
    ConcreteBehavior,
    StructuralOmission,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct BehaviorWitness {
    // Same restricted JSON literal AST as common::Point; Lean elaboration checks
    // its types. No model-supplied Lean expression enters the harness.
    pub point: Point,
    pub claimed_predicate_truth: bool,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum WitnessStatus {
    Confirmed,
    Refuted,
    Unchecked,
}
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct WitnessEvidence {
    pub status: WitnessStatus,
    pub reason: String,
    pub source_sha256: String,
    pub public_sha256: String,
    pub nlfp_sha256: String,
    pub witness_sha256: String,
    pub audit_receipt: Option<std::path::PathBuf>,
}
fn mode(f: &SemanticFinding) -> EvidenceMode {
    f.evidence_mode.unwrap_or(match f.kind {
        SemanticFindingKind::ConcretePublicViolation => EvidenceMode::ConcreteBehavior,
        _ => EvidenceMode::StructuralOmission,
    })
}
pub(super) fn valid_mode(f: &SemanticFinding) -> bool {
    !(f.kind == SemanticFindingKind::ConcretePublicViolation
        && mode(f) != EvidenceMode::ConcreteBehavior)
}
pub(super) fn actionable_finding(f: &SemanticFinding) -> bool {
    if !valid_mode(f)
        || !f
            .repair_grounding
            .as_ref()
            .is_some_and(|g| g.status == RepairGroundingStatus::Determined && g.bounded())
    {
        return false;
    }
    match mode(f) {
        EvidenceMode::StructuralOmission => f.witness.is_none(),
        EvidenceMode::ConcreteBehavior => f
            .machine_witness
            .as_ref()
            .is_some_and(|e| e.status == WitnessStatus::Confirmed && f.witness.is_some()),
    }
}
pub(super) fn actionable_review(review: &SemanticReview) -> SemanticReview {
    let mut result = review.clone();
    result.findings.retain(actionable_finding);
    // A free-form model instruction may depend on excluded findings or invent
    // a mapping. Only the retained findings and a generic instruction authorize
    // correction. The original instruction stays in the observation receipt.
    result.correction = None;
    result
}
pub(super) fn validate_finding_authority(
    f: &SemanticFinding,
    task: &PublicTask,
    nlfp: &NonEmpty,
    source: &str,
) -> Result<()> {
    ensure!(
        actionable_finding(f),
        "undetermined repair grounding or unverified candidate behavior cannot authorize correction"
    );
    if mode(f) == EvidenceMode::ConcreteBehavior {
        let e = f
            .machine_witness
            .as_ref()
            .context("missing machine evidence")?;
        ensure!(
            e.source_sha256 == sha256(source.as_bytes())?
                && e.public_sha256 == json_sha256(task)?
                && e.nlfp_sha256 == sha256(nlfp.as_str().as_bytes())?
                && e.witness_sha256 == json_sha256(&f.witness)?
                && e.audit_receipt.is_some(),
            "stale or unbound witness authority"
        );
    }
    Ok(())
}
pub(super) async fn check_review_witnesses<F, Fut>(
    review: &mut SemanticReview,
    task: &PublicTask,
    nlfp: &NonEmpty,
    source: &str,
    mut check: F,
) where
    F: FnMut(Point) -> Fut,
    Fut: std::future::Future<Output = Result<super::super::common::PointTruth>>,
{
    let mut checks = 0;
    for f in &mut review.findings {
        if valid_mode(f) && mode(f) != EvidenceMode::ConcreteBehavior && f.witness.is_none() {
            continue;
        }
        let mut evidence = WitnessEvidence {
            status: WitnessStatus::Unchecked,
            reason: "missing_witness".into(),
            source_sha256: sha256(source.as_bytes()).expect("source hash"),
            public_sha256: json_sha256(task).expect("public hash"),
            nlfp_sha256: sha256(nlfp.as_str().as_bytes()).expect("NLFP hash"),
            witness_sha256: json_sha256(&f.witness).expect("witness hash"),
            audit_receipt: None,
        };
        if !valid_mode(f) {
            evidence.reason = "concrete_kind_with_structural_mode".into();
        } else if let Some(w) = &f.witness {
            if mode(f) == EvidenceMode::StructuralOmission {
                evidence.reason = "structural_mode_with_behavior_witness".into();
            } else if checks >= MAX_WITNESS_CHECKS_PER_REVIEW {
                evidence.reason = "global_review_witness_budget_exhausted".into();
            } else {
                // Malformed literals are explicit UNKNOWN, not format retries.
                let point = task
                    .type_desc()
                    .and_then(|desc| w.point.typed_proposition(&desc))
                    .map(|_| w.point.clone());
                match point {
                    Err(error) => evidence.reason = format!("invalid_point: {error}"),
                    Ok(point) => {
                        checks += 1;
                        match check(point).await {
                            Err(error) => evidence.reason = format!("checker_error: {error:#}"),
                            Ok(outcome) => {
                                evidence.audit_receipt = Some(outcome.audit_receipt);
                                match outcome.proven {
                                    None => {
                                        evidence.reason = "unresolved_no_polarity_proved".into()
                                    }
                                    Some((truth, checked)) if checked.ok => {
                                        evidence.status = if truth == w.claimed_predicate_truth {
                                            WitnessStatus::Confirmed
                                        } else {
                                            WitnessStatus::Refuted
                                        };
                                        evidence.reason = "exact_candidate_polarity_proved_public_truth_unverified".into();
                                    }
                                    Some(_) => {
                                        evidence.reason = "invalid_unsuccessful_proof".into()
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        f.machine_witness = Some(evidence);
    }
}
