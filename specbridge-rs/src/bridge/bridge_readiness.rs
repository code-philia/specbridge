//! Source-bound public review diagnostics and essential-gap admission.
//! A known gap and authority to change source are separate questions; neither
//! these states nor a behavior proof certify the public semantics.
//! No syntax-based vacuity classifier lives here.
use super::*;

#[cfg(test)]
#[path = "bridge_readiness_tests.rs"]
mod tests;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum ReadinessState {
    Incomplete,
    Unresolved,
    NoIdentifiedGap,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(super) enum ReadinessReason {
    ReviewUnavailable,
    ReviewContextUnbound,
    ReviewUncertain,
    NoGapIdentifiedByReview,
    BoundStructuralFinding,
    ConfirmedCandidateBehavior,
    InvalidEvidenceMode,
    BehaviorClaimUnverified,
    BehaviorClaimRefuted,
    BehaviorClaimUnchecked,
    BehaviorEvidenceUnbound,
    RetainedEssentialGapForSameSource,
    RepairGroundingAbsent,
    RepairGroundingMissing,
    RepairGroundingUnresolved,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct ReadinessFinding {
    pub finding_index: usize,
    pub kind: SemanticFindingKind,
    pub state: ReadinessState,
    pub reasons: Vec<ReadinessReason>,
    pub repair_grounding_status: Option<RepairGroundingStatus>,
    // Only context-bound text is retained. This remains a fallible public model
    // judgment, including when Lean confirms the candidate's point behavior.
    pub public_basis: String,
    pub source_evidence: String,
    pub explanation: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct CandidateReadiness {
    pub schema: String,
    pub source_sha256: String,
    pub public_sha256: String,
    pub nlfp_sha256: String,
    pub state: ReadinessState,
    pub reasons: Vec<ReadinessReason>,
    pub outstanding_findings: Vec<ReadinessFinding>,
    pub scope: String,
}

fn evidence_mode(finding: &SemanticFinding) -> EvidenceMode {
    finding.evidence_mode.unwrap_or(match finding.kind {
        SemanticFindingKind::ConcretePublicViolation => EvidenceMode::ConcreteBehavior,
        _ => EvidenceMode::StructuralOmission,
    })
}

fn context_hashes(data: &Value) -> Result<(String, String, String)> {
    let source = data["candidate_source"]
        .as_str()
        .context("missing readiness source")?;
    let task: PublicTask = serde_json::from_value(data["public_task"].clone())?;
    let nlfp: NonEmpty = serde_json::from_value(data["nlfp"].clone())?;
    Ok((
        sha256(source.as_bytes())?,
        json_sha256(&task)?,
        sha256(nlfp.as_str().as_bytes())?,
    ))
}

impl CandidateReadiness {
    /// Only a context-bound essential-output diagnosis can block completion.
    /// Unknown/refuted behavior allegations remain unresolved.
    pub(super) fn blocks_complete_candidate(&self) -> bool {
        self.state == ReadinessState::Incomplete
            && self.outstanding_findings.iter().any(|finding| {
                finding.state == ReadinessState::Incomplete
                    && matches!(
                        finding.kind,
                        SemanticFindingKind::VacuousTautology
                            | SemanticFindingKind::UnconnectedWitness
                            | SemanticFindingKind::OutputRoleReversal
                    )
            })
    }

    /// A reload guard, not validation of the diagnostic's semantic truth.
    pub(super) fn matches_context(&self, data: &Value) -> Result<bool> {
        let (source, public, nlfp) = context_hashes(data)?;
        Ok(self.schema == "rust-native-candidate-readiness/v1"
            && self.source_sha256 == source
            && self.public_sha256 == public
            && self.nlfp_sha256 == nlfp)
    }
}

/// Preserve a bound essential-gap diagnosis across a no-op correction. A later
/// PASS/UNKNOWN alone cannot erase it for the exact same source/task/NLFP.
pub(super) fn retain_same_source_gap(
    previous: Option<&CandidateReadiness>,
    current: CandidateReadiness,
) -> CandidateReadiness {
    if let Some(previous) = previous
        && previous.blocks_complete_candidate()
        && !current.blocks_complete_candidate()
        && previous.source_sha256 == current.source_sha256
        && previous.public_sha256 == current.public_sha256
        && previous.nlfp_sha256 == current.nlfp_sha256
    {
        let mut retained = previous.clone();
        if !retained
            .reasons
            .contains(&ReadinessReason::RetainedEssentialGapForSameSource)
        {
            retained
                .reasons
                .push(ReadinessReason::RetainedEssentialGapForSameSource);
        }
        return retained;
    }
    current
}

/// Derive diagnostics against the exact current review payload, independently of
/// effective_status, actionable_finding, correction_status, and repair_route.
/// `data` must be built with semantic_review_data and permitted public support.
/// This helper performs no I/O, parser guessing, mutation, or format recovery.
pub(super) fn candidate_readiness(
    data: &Value,
    observation: Option<&ReviewedSemantic>,
) -> Result<CandidateReadiness> {
    let (source_sha256, public_sha256, nlfp_sha256) = context_hashes(data)?;
    let task: PublicTask = serde_json::from_value(data["public_task"].clone())?;
    let mut result = CandidateReadiness {
        schema: "rust-native-candidate-readiness/v1".into(),
        source_sha256,
        public_sha256,
        nlfp_sha256,
        state: ReadinessState::Unresolved,
        reasons: Vec::new(),
        outstanding_findings: Vec::new(),
        scope: "bound public model diagnosis, not semantic PASS or machine proof of public semantics; essential output gaps block completion; candidate behavior evidence does not authorize missing repair deltas".into(),
    };
    let Some(observation) = observation else {
        result.reasons.push(ReadinessReason::ReviewUnavailable);
        return Ok(result);
    };
    // Rebind on every derivation: an observation can be reused with a changed
    // source, public task, or support payload. Never copy unbound finding text.
    if observation.validation_error.is_some() || observation.review.validate_context(data).is_err()
    {
        result.reasons.push(ReadinessReason::ReviewContextUnbound);
        return Ok(result);
    }
    for (finding_index, finding) in observation.review.findings.iter().enumerate() {
        let mut reasons = Vec::new();
        let state = if observation.review.status != SemanticReviewStatus::Violation {
            reasons.push(ReadinessReason::ReviewUncertain);
            ReadinessState::Unresolved
        } else if !valid_mode(finding)
            || (evidence_mode(finding) == EvidenceMode::StructuralOmission
                && finding.witness.is_some())
        {
            reasons.push(ReadinessReason::InvalidEvidenceMode);
            ReadinessState::Unresolved
        } else if evidence_mode(finding) == EvidenceMode::StructuralOmission {
            reasons.push(ReadinessReason::BoundStructuralFinding);
            ReadinessState::Incomplete
        } else if let (Some(witness), Some(evidence)) = (&finding.witness, &finding.machine_witness)
        {
            if evidence.source_sha256 != result.source_sha256
                || evidence.public_sha256 != result.public_sha256
                || evidence.nlfp_sha256 != result.nlfp_sha256
                || evidence.witness_sha256 != json_sha256(&finding.witness)?
                || (evidence.status != WitnessStatus::Unchecked && evidence.audit_receipt.is_none())
                || (evidence.status != WitnessStatus::Unchecked
                    && task
                        .type_desc()
                        .and_then(|desc| witness.point.typed_proposition(&desc))
                        .is_err())
            {
                reasons.push(ReadinessReason::BehaviorEvidenceUnbound);
                ReadinessState::Unresolved
            } else {
                match evidence.status {
                    WitnessStatus::Confirmed => {
                        reasons.push(ReadinessReason::ConfirmedCandidateBehavior);
                        ReadinessState::Incomplete
                    }
                    WitnessStatus::Refuted => {
                        reasons.push(ReadinessReason::BehaviorClaimRefuted);
                        ReadinessState::Unresolved
                    }
                    WitnessStatus::Unchecked => {
                        reasons.push(ReadinessReason::BehaviorClaimUnchecked);
                        ReadinessState::Unresolved
                    }
                }
            }
        } else {
            reasons.push(ReadinessReason::BehaviorClaimUnverified);
            ReadinessState::Unresolved
        };
        match finding.repair_grounding.as_ref().map(|g| g.status) {
            None => reasons.push(ReadinessReason::RepairGroundingAbsent),
            Some(RepairGroundingStatus::Missing) => {
                reasons.push(ReadinessReason::RepairGroundingMissing)
            }
            Some(RepairGroundingStatus::Unresolved) => {
                reasons.push(ReadinessReason::RepairGroundingUnresolved)
            }
            Some(RepairGroundingStatus::Determined) => (),
        }
        for reason in &reasons {
            if !result.reasons.contains(reason) {
                result.reasons.push(*reason);
            }
        }
        result.outstanding_findings.push(ReadinessFinding {
            finding_index,
            kind: finding.kind.clone(),
            state,
            reasons,
            repair_grounding_status: finding.repair_grounding.as_ref().map(|g| g.status),
            public_basis: finding.public_basis.clone(),
            source_evidence: finding.source_evidence.clone(),
            explanation: finding.explanation.clone(),
        });
    }
    result.state = if result
        .outstanding_findings
        .iter()
        .any(|f| f.state == ReadinessState::Incomplete)
    {
        ReadinessState::Incomplete
    } else if observation.review.status == SemanticReviewStatus::Pass {
        result
            .reasons
            .push(ReadinessReason::NoGapIdentifiedByReview);
        ReadinessState::NoIdentifiedGap
    } else {
        if observation.review.status == SemanticReviewStatus::Unknown
            && !result.reasons.contains(&ReadinessReason::ReviewUncertain)
        {
            result.reasons.push(ReadinessReason::ReviewUncertain);
        }
        ReadinessState::Unresolved
    };
    Ok(result)
}
