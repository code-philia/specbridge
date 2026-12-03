//! Offline diagnostics tests. Synthetic witness receipts test provenance and
//! classification, not Lean proof validity or public semantic correctness.
use super::*;

fn fixture(source: &str) -> Value {
    semantic_review_data(
        &PublicTask::new(
            "readiness-public",
            "Return a canonical encoding of the input.",
            "def implementation (x : Nat) : Nat",
            vec![],
        )
        .unwrap(),
        &NonEmpty::new("The public encoding grammar is unspecified.").unwrap(),
        source,
        json!({}),
    )
}

fn finding(source_evidence: &str) -> SemanticFinding {
    SemanticFinding {
        kind: SemanticFindingKind::UnconnectedWitness,
        public_basis: "Return a canonical encoding of the input.".into(),
        source_evidence: source_evidence.into(),
        explanation: "The output is not related to the requested encoding (public model judgment)."
            .into(),
        repair_grounding: Some(RepairGrounding {
            status: RepairGroundingStatus::Missing,
            public_basis: "Return a canonical encoding of the input.".into(),
            semantic_delta: "Relate output to the input encoding.".into(),
            rationale: "The public wording supplies no encoding grammar.".into(),
        }),
        evidence_mode: Some(EvidenceMode::StructuralOmission),
        witness: None,
        machine_witness: None,
    }
}
fn reviewed(data: &Value, findings: Vec<SemanticFinding>) -> ReviewedSemantic {
    ReviewedSemantic::bind(
        SemanticReview {
            status: SemanticReviewStatus::Violation,
            findings,
            correction: None,
            uncertainty: None,
        },
        data,
    )
}
fn behavior(data: &Value, status: WitnessStatus) -> SemanticFinding {
    let mut f = finding("True");
    f.kind = SemanticFindingKind::VacuousTautology;
    f.evidence_mode = Some(EvidenceMode::ConcreteBehavior);
    f.witness = Some(BehaviorWitness {
        point: Point {
            arguments: vec![json!(2)],
            output: json!(7),
        },
        claimed_predicate_truth: true,
    });
    let (source_sha256, public_sha256, nlfp_sha256) = context_hashes(data).unwrap();
    f.machine_witness = Some(WitnessEvidence {
        status,
        reason: "synthetic local test evidence; not an actual Lean proof".into(),
        source_sha256,
        public_sha256,
        nlfp_sha256,
        witness_sha256: json_sha256(&f.witness).unwrap(),
        audit_receipt: (status != WitnessStatus::Unchecked).then(|| "synthetic-proof.json".into()),
    });
    f
}

#[test]
fn bound_nontrivial_disconnected_output_survives_missing_repair() -> Result<()> {
    let data = fixture(
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := x = x ∧ ∃ y : Nat, y = x + 1",
    );
    let observation = reviewed(&data, vec![finding("x = x ∧ ∃ y : Nat, y = x + 1")]);
    assert_eq!(observation.effective_status, SemanticReviewStatus::Unknown);
    assert_ne!(observation.repair_route, RepairRoute::CorrectBounded);
    let readiness = candidate_readiness(&data, Some(&observation))?;
    assert_eq!(readiness.state, ReadinessState::Incomplete);
    assert_eq!(readiness.outstanding_findings.len(), 1);
    assert!(
        readiness
            .reasons
            .contains(&ReadinessReason::BoundStructuralFinding)
    );
    assert!(
        readiness
            .reasons
            .contains(&ReadinessReason::RepairGroundingMissing)
    );
    assert_eq!(
        semantic_review_receipt_fields(Some(&observation))["effective_status"],
        "unknown"
    );
    Ok(())
}

#[test]
fn confirmed_behavior_vacuity_survives_missing_grammar() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    let observation = reviewed(&data, vec![behavior(&data, WitnessStatus::Confirmed)]);
    assert_eq!(observation.effective_status, SemanticReviewStatus::Unknown);
    assert!(actionable_review(&observation.review).findings.is_empty());
    let result = candidate_readiness(&data, Some(&observation))?;
    assert_eq!(result.state, ReadinessState::Incomplete);
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::ConfirmedCandidateBehavior)
    );
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::RepairGroundingMissing)
    );
    Ok(())
}

#[test]
fn pass_without_evidence_is_no_identified_gap_and_syntax_does_not_classify() -> Result<()> {
    for source in [
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True",
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := ∃ y, f x = y",
    ] {
        let data = fixture(source);
        let observation = ReviewedSemantic::bind(
            SemanticReview {
                status: SemanticReviewStatus::Pass,
                findings: vec![],
                correction: None,
                uncertainty: None,
            },
            &data,
        );
        let result = candidate_readiness(&data, Some(&observation))?;
        assert_eq!(result.state, ReadinessState::NoIdentifiedGap);
        assert!(result.outstanding_findings.is_empty());
        assert!(result.scope.contains("not semantic PASS"));
    }
    Ok(())
}

#[test]
fn unbound_original_violation_is_unresolved_without_copying_findings() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    let mut f = finding("True");
    f.public_basis = "invented public requirement".into();
    let observation = reviewed(&data, vec![f]);
    assert_eq!(observation.review.status, SemanticReviewStatus::Violation);
    let result = candidate_readiness(&data, Some(&observation))?;
    assert_eq!(result.state, ReadinessState::Unresolved);
    assert_eq!(result.reasons, vec![ReadinessReason::ReviewContextUnbound]);
    assert!(result.outstanding_findings.is_empty());
    Ok(())
}

#[test]
fn refuted_unchecked_and_unverified_claims_are_not_incomplete() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    for (status, reason) in [
        (
            WitnessStatus::Refuted,
            ReadinessReason::BehaviorClaimRefuted,
        ),
        (
            WitnessStatus::Unchecked,
            ReadinessReason::BehaviorClaimUnchecked,
        ),
    ] {
        let observation = reviewed(&data, vec![behavior(&data, status)]);
        let result = candidate_readiness(&data, Some(&observation))?;
        assert_eq!(result.state, ReadinessState::Unresolved);
        assert!(result.reasons.contains(&reason));
    }
    let mut f = behavior(&data, WitnessStatus::Confirmed);
    f.machine_witness = None;
    f.repair_grounding = None;
    let result = candidate_readiness(&data, Some(&reviewed(&data, vec![f])))?;
    assert_eq!(result.state, ReadinessState::Unresolved);
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::BehaviorClaimUnverified)
    );
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::RepairGroundingAbsent)
    );
    Ok(())
}

#[test]
fn reload_and_rederive_reject_changed_source_public_nlfp_or_witness() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    let observation = reviewed(&data, vec![behavior(&data, WitnessStatus::Confirmed)]);
    let result = candidate_readiness(&data, Some(&observation))?;
    let reloaded: CandidateReadiness = serde_json::from_value(serde_json::to_value(&result)?)?;
    assert_eq!(result, reloaded);
    assert!(reloaded.matches_context(&data)?);
    for field in ["candidate_source", "public_task", "nlfp"] {
        let mut changed = data.clone();
        match field {
            "candidate_source" => {
                changed[field] = json!(format!(
                    "{}\n-- changed source",
                    data[field].as_str().unwrap()
                ))
            }
            "public_task" => {
                changed[field]["natural_language"] =
                    json!("Return a canonical encoding of the input. Additional public wording.")
            }
            _ => changed[field] = json!("Changed public interpretation."),
        }
        assert!(!reloaded.matches_context(&changed)?, "{field}");
        let fresh = candidate_readiness(&changed, Some(&observation))?;
        assert_ne!(fresh.state, ReadinessState::Incomplete, "{field}");
    }
    let mut changed = observation.clone();
    changed.review.findings[0]
        .witness
        .as_mut()
        .unwrap()
        .point
        .output = json!(8);
    let fresh = candidate_readiness(&data, Some(&changed))?;
    assert_eq!(fresh.state, ReadinessState::Unresolved);
    assert!(
        fresh
            .reasons
            .contains(&ReadinessReason::BehaviorEvidenceUnbound)
    );
    Ok(())
}

#[test]
fn missing_review_unknown_review_and_invalid_mode_remain_unresolved() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    assert_eq!(
        candidate_readiness(&data, None)?.reasons,
        vec![ReadinessReason::ReviewUnavailable]
    );
    let unknown = ReviewedSemantic::bind(
        SemanticReview {
            status: SemanticReviewStatus::Unknown,
            findings: vec![],
            correction: None,
            uncertainty: Some("No public grammar.".into()),
        },
        &data,
    );
    assert_eq!(
        candidate_readiness(&data, Some(&unknown))?.state,
        ReadinessState::Unresolved
    );
    let mut f = finding("True");
    f.kind = SemanticFindingKind::ConcretePublicViolation;
    let result = candidate_readiness(&data, Some(&reviewed(&data, vec![f])))?;
    assert_eq!(result.state, ReadinessState::Unresolved);
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::InvalidEvidenceMode)
    );
    Ok(())
}

#[test]
fn two_output_points_use_production_propositions_and_bind_each_witness() -> Result<()> {
    let source =
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := x = x ∧ ∃ y : Nat, y = x + 1";
    let data = fixture(source);
    for output in [0, 7] {
        let mut f = behavior(&data, WitnessStatus::Confirmed);
        f.kind = SemanticFindingKind::UnconnectedWitness;
        f.source_evidence = "x = x ∧ ∃ y : Nat, y = x + 1".into();
        f.witness.as_mut().unwrap().point.output = json!(output);
        let proposition = f.witness.as_ref().unwrap().point.proposition()?;
        assert_eq!(
            proposition,
            format!(
                "∀ implementation, implementation (2) = ({output}) → (problem_spec implementation (2))"
            )
        );
        // Synthetic confirmed evidence isolates source/point binding. The test
        // does not claim that constructing a proposition proves its polarity.
        f.machine_witness.as_mut().unwrap().witness_sha256 = json_sha256(&f.witness)?;
        let observation = reviewed(&data, vec![f]);
        let result = candidate_readiness(&data, Some(&observation))?;
        assert_eq!(result.state, ReadinessState::Incomplete);
        assert_eq!(result.source_sha256, sha256(source.as_bytes())?);
        let mut stale = observation;
        stale.review.findings[0]
            .witness
            .as_mut()
            .unwrap()
            .point
            .output = json!(output + 1);
        assert_eq!(
            candidate_readiness(&data, Some(&stale))?.state,
            ReadinessState::Unresolved
        );
    }
    Ok(())
}

#[tokio::test]
async fn incomplete_core_is_retained_for_audit_but_not_admitted_as_complete() -> Result<()> {
    let source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True";
    let data = fixture(source);
    let observation = reviewed(&data, vec![behavior(&data, WitnessStatus::Confirmed)]);
    let saved = std::cell::Cell::new(0);
    let output = bounded_semantic_review(
        NonEmpty::new(source)?,
        |_| std::future::ready(Ok(observation.clone())),
        |_, _| async { panic!("missing grammar cannot authorize correction") },
        |candidate, review, failure, attempted, previous| {
            assert_eq!(candidate.as_str(), source);
            assert!(failure.is_none());
            assert!(!attempted);
            assert!(previous.is_none());
            assert_eq!(
                candidate_readiness(&data, review)?.state,
                ReadinessState::Incomplete
            );
            saved.set(saved.get() + 1);
            Ok(())
        },
    )
    .await?;
    assert_eq!(output.as_str(), source);
    assert_eq!(saved.get(), 1);
    let diagnostic = candidate_readiness(&data, Some(&observation))?;
    assert!(diagnostic.blocks_complete_candidate());
    assert!(
        admit_reviewed_source(output, Some(&diagnostic))
            .unwrap_err()
            .to_string()
            .contains("candidate_incomplete")
    );
    Ok(())
}

#[test]
fn incomplete_finding_dominates_mixed_unverified_claim_and_authority_is_independent() -> Result<()>
{
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    let mut structural = finding("True");
    structural.repair_grounding.as_mut().unwrap().status = RepairGroundingStatus::Unresolved;
    let observation = reviewed(
        &data,
        vec![behavior(&data, WitnessStatus::Unchecked), structural],
    );
    let result = candidate_readiness(&data, Some(&observation))?;
    assert_eq!(result.state, ReadinessState::Incomplete);
    assert_eq!(
        result.outstanding_findings[0].state,
        ReadinessState::Unresolved
    );
    assert_eq!(
        result.outstanding_findings[1].state,
        ReadinessState::Incomplete
    );
    assert!(
        result
            .reasons
            .contains(&ReadinessReason::RepairGroundingUnresolved)
    );
    Ok(())
}

#[test]
fn uncertain_model_finding_does_not_become_a_known_gap() -> Result<()> {
    let data = fixture("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True");
    let observation = ReviewedSemantic::bind(
        SemanticReview {
            status: SemanticReviewStatus::Unknown,
            findings: vec![finding("True")],
            correction: None,
            uncertainty: Some("Public evidence does not settle this alleged omission.".into()),
        },
        &data,
    );
    let result = candidate_readiness(&data, Some(&observation))?;
    assert_eq!(result.state, ReadinessState::Unresolved);
    assert!(
        result
            .outstanding_findings
            .iter()
            .all(|f| f.state == ReadinessState::Unresolved)
    );
    Ok(())
}

#[test]
fn admission_preserves_unknown_refuted_pass_and_unresolved_auxiliary_cases() -> Result<()> {
    let source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True";
    let data = fixture(source);
    for observation in [
        None,
        Some(reviewed(
            &data,
            vec![behavior(&data, WitnessStatus::Refuted)],
        )),
        Some(reviewed(
            &data,
            vec![behavior(&data, WitnessStatus::Unchecked)],
        )),
        Some(ReviewedSemantic::bind(
            SemanticReview {
                status: SemanticReviewStatus::Pass,
                findings: vec![],
                correction: None,
                uncertainty: None,
            },
            &data,
        )),
    ] {
        let diagnostic = candidate_readiness(&data, observation.as_ref())?;
        assert!(!diagnostic.blocks_complete_candidate());
        assert_eq!(
            admit_reviewed_source(NonEmpty::new(source)?, Some(&diagnostic))?.as_str(),
            source
        );
    }
    let observation = reviewed(&data, vec![finding("True")]);
    let mut diagnostic = candidate_readiness(&data, Some(&observation))?;
    diagnostic.source_sha256 = "stale-source".into();
    assert!(
        admit_reviewed_source(NonEmpty::new(source)?, Some(&diagnostic))
            .unwrap_err()
            .to_string()
            .contains("readiness/source mismatch")
    );
    Ok(())
}

#[tokio::test]
async fn final_admission_uses_corrected_source_review_and_blocks_failed_repair_fallback()
-> Result<()> {
    let initial = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True";
    let corrected = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x";
    for fail_correction in [false, true] {
        let saved = std::cell::RefCell::new(None);
        let output = bounded_semantic_review(
            NonEmpty::new(initial)?,
            |source| async move {
                let data = fixture(source.as_str());
                if source.as_str() == initial {
                    let mut f = finding("True");
                    f.repair_grounding.as_mut().unwrap().status = RepairGroundingStatus::Determined;
                    Ok(reviewed(&data, vec![f]))
                } else {
                    Ok(ReviewedSemantic::bind(
                        SemanticReview {
                            status: SemanticReviewStatus::Pass,
                            findings: vec![],
                            correction: None,
                            uncertainty: None,
                        },
                        &data,
                    ))
                }
            },
            |_, _| async move {
                if fail_correction {
                    anyhow::bail!("synthetic correction transport failure");
                }
                NonEmpty::new(corrected)
            },
            |source, observation, _, _, _| {
                *saved.borrow_mut() =
                    Some(candidate_readiness(&fixture(source.as_str()), observation)?);
                Ok(())
            },
        )
        .await?;
        let diagnostic = saved.into_inner().unwrap();
        let admission = admit_reviewed_source(output, Some(&diagnostic));
        if fail_correction {
            assert!(
                admission
                    .unwrap_err()
                    .to_string()
                    .contains("candidate_incomplete")
            );
        } else {
            assert_eq!(admission?.as_str(), corrected);
        }
    }
    Ok(())
}

#[tokio::test]
async fn no_op_correction_cannot_erase_same_source_gap_with_pass_or_unknown() -> Result<()> {
    let source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True";
    for next_status in [SemanticReviewStatus::Pass, SemanticReviewStatus::Unknown] {
        let count = std::cell::Cell::new(0);
        let retained = std::cell::RefCell::new(None);
        let result = bounded_semantic_review(
            NonEmpty::new(source)?,
            |_| {
                let data = fixture(source);
                let index = count.get();
                count.set(index + 1);
                let observation = if index == 0 {
                    let mut f = finding("True");
                    f.repair_grounding.as_mut().unwrap().status = RepairGroundingStatus::Determined;
                    reviewed(&data, vec![f])
                } else {
                    ReviewedSemantic::bind(
                        SemanticReview {
                            status: next_status,
                            findings: vec![],
                            correction: None,
                            uncertainty: (next_status == SemanticReviewStatus::Unknown)
                                .then(|| "uncertain after unchanged source".into()),
                        },
                        &data,
                    )
                };
                std::future::ready(Ok(observation))
            },
            |same, _| std::future::ready(Ok(same)),
            |candidate, observation, _, _, _| {
                let diagnostic = candidate_readiness(&fixture(candidate.as_str()), observation)?;
                let diagnostic = retain_same_source_gap(retained.borrow().as_ref(), diagnostic);
                *retained.borrow_mut() = Some(diagnostic);
                Ok(())
            },
        )
        .await?;
        let diagnostic = retained.into_inner().unwrap();
        assert!(
            diagnostic
                .reasons
                .contains(&ReadinessReason::RetainedEssentialGapForSameSource)
        );
        assert!(
            admit_reviewed_source(result, Some(&diagnostic))
                .unwrap_err()
                .to_string()
                .contains("candidate_incomplete")
        );
        assert_eq!(count.get(), 2);
    }
    Ok(())
}

#[test]
fn same_source_history_never_crosses_changed_public_or_nlfp_context() -> Result<()> {
    let source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True";
    let data = fixture(source);
    let old = candidate_readiness(&data, Some(&reviewed(&data, vec![finding("True")])))?;
    for field in ["source_sha256", "public_sha256", "nlfp_sha256"] {
        let mut current = candidate_readiness(&data, None)?;
        match field {
            "source_sha256" => current.source_sha256 = "different".into(),
            "public_sha256" => current.public_sha256 = "different".into(),
            _ => current.nlfp_sha256 = "different".into(),
        }
        assert!(!retain_same_source_gap(Some(&old), current).blocks_complete_candidate());
    }
    Ok(())
}
