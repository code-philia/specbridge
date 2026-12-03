//! v24 local regressions: public grounding remains model judgment.
use super::*;
use std::cell::Cell;

fn finding(status: Option<RepairGroundingStatus>) -> SemanticFinding {
    SemanticFinding {
        kind: SemanticFindingKind::VacuousTautology,
        public_basis: "Parse the music.".into(),
        source_evidence: "True".into(),
        explanation: "The predicate leaves the result unconstrained.".into(),
        repair_grounding: status.map(|status| RepairGrounding {
            status,
            public_basis: "Parse the music.".into(),
            semantic_delta: "Replace the vacuous relation with the public music relation.".into(),
            rationale: "No grammar or duration table is supplied; this is a public model judgment."
                .into(),
        }),
        evidence_mode: None,
        witness: None,
        machine_witness: None,
    }
}
fn task() -> PublicTask {
    PublicTask::new(
        "grounding-synthetic",
        "Parse the music.",
        "def implementation (s : String) : List Nat",
        vec![],
    )
    .unwrap()
}
fn review(findings: Vec<SemanticFinding>) -> SemanticReview {
    SemanticReview {
        status: SemanticReviewStatus::Violation,
        findings,
        correction: None,
        uncertainty: None,
    }
}
fn context() -> Value {
    semantic_review_data(
        &task(),
        &n("Advisory table has no authority."),
        "def problem_spec : Prop := True",
        json!({}),
    )
}

#[tokio::test]
async fn grounding_route_matrix_preserves_original_and_stops_null_fallback() -> Result<()> {
    for (status, route, corrections) in [
        (None, RepairRoute::Unknown, 0),
        (
            Some(RepairGroundingStatus::Unresolved),
            RepairRoute::Unknown,
            0,
        ),
        (
            Some(RepairGroundingStatus::Missing),
            RepairRoute::NeedsPublicClarification,
            0,
        ),
        (
            Some(RepairGroundingStatus::Determined),
            RepairRoute::CorrectBounded,
            1,
        ),
    ] {
        let raw = review(vec![finding(status)]);
        let observed = ReviewedSemantic::bind(raw.clone(), &context());
        assert_eq!(observed.repair_route, route);
        let receipt = semantic_review_receipt_fields(Some(&observed));
        assert_eq!(receipt["original_review"], serde_json::to_value(&raw)?);
        assert!(
            receipt["repair_grounding_scope"]
                .as_str()
                .unwrap()
                .contains("public_model_judgment_only")
        );
        let calls = Cell::new(0);
        let output = bounded_semantic_review(
            n("True"),
            |_| std::future::ready(Ok(observed.clone())),
            |source, retained| {
                calls.set(calls.get() + 1);
                assert_eq!(retained.findings.len(), 1);
                assert!(retained.correction.is_none());
                std::future::ready(Ok(source))
            },
            |_, _, _, _, _| Ok(()),
        )
        .await?;
        assert_eq!(output.as_str(), "True");
        assert_eq!(calls.get(), corrections);
    }
    Ok(())
}

#[test]
fn grounding_citations_bind_public_provenance_and_prose_is_not_machine_proof() {
    for quote in [
        "Advisory table has no authority.",
        "Parse different music.",
        "Invented grammar",
        "",
    ] {
        let mut f = finding(Some(RepairGroundingStatus::Determined));
        f.repair_grounding.as_mut().unwrap().public_basis = quote.into();
        let observed = ReviewedSemantic::bind(review(vec![f]), &context());
        assert_eq!(observed.repair_route, RepairRoute::Unknown);
        assert!(observed.validation_error.is_some());
    }
    let mut normalized = finding(Some(RepairGroundingStatus::Determined));
    normalized.repair_grounding.as_mut().unwrap().public_basis = "Parse  the music.".into();
    let observed = ReviewedSemantic::bind(review(vec![normalized]), &context());
    assert_eq!(observed.repair_route, RepairRoute::CorrectBounded);
    assert!(observed.validation_error.is_none());
    assert!(observed.review.findings[0].machine_witness.is_none());
    let mut f = finding(Some(RepairGroundingStatus::Missing));
    f.explanation =
        "The model claims verified proof; this must not override missing authority.".into();
    assert!(!actionable_finding(&f));
    for field in ["semantic_delta", "rationale"] {
        let mut value =
            serde_json::to_value(finding(Some(RepairGroundingStatus::Determined))).unwrap();
        value["repair_grounding"][field] = json!("");
        let raw = review(vec![serde_json::from_value(value).unwrap()]);
        raw.validate().unwrap(); // Evidence failure is post-response, not four format retries.
        assert_eq!(
            ReviewedSemantic::bind(raw, &context()).repair_route,
            RepairRoute::Unknown
        );
    }
}

#[tokio::test]
async fn mixed_grounding_keeps_only_independent_determined_delta_and_residual_receipt() -> Result<()>
{
    let findings = vec![
        finding(Some(RepairGroundingStatus::Missing)),
        finding(None),
        finding(Some(RepairGroundingStatus::Unresolved)),
        finding(Some(RepairGroundingStatus::Determined)),
    ];
    let raw = review(findings.clone());
    let observed = ReviewedSemantic::bind(raw, &context());
    assert_eq!(observed.repair_route, RepairRoute::CorrectBounded);
    assert_eq!(
        semantic_review_receipt_fields(Some(&observed))["retained_diagnostics"]
            .as_array()
            .unwrap()
            .len(),
        3
    );
    let calls = Cell::new(0);
    bounded_semantic_review(
        n("True"),
        |_| {
            let next = if calls.get() == 0 {
                observed.clone()
            } else {
                ReviewedSemantic::bind(review(findings[..3].to_vec()), &context())
            };
            std::future::ready(Ok(next))
        },
        |source, retained| {
            calls.set(calls.get() + 1);
            assert_eq!(retained.findings, vec![findings[3].clone()]);
            assert!(retained.correction.is_none());
            std::future::ready(Ok(source))
        },
        |_, observation, _, attempted, _| {
            if attempted {
                assert_eq!(
                    observation.unwrap().repair_route,
                    RepairRoute::NeedsPublicClarification
                );
            }
            Ok(())
        },
    )
    .await?;
    assert_eq!(calls.get(), 1);
    Ok(())
}

#[tokio::test]
async fn concrete_structural_mode_never_bypasses_witness_gate() {
    for witness in [false, true] {
        let mut f = finding(Some(RepairGroundingStatus::Determined));
        f.kind = SemanticFindingKind::ConcretePublicViolation;
        f.evidence_mode = Some(EvidenceMode::StructuralOmission);
        if witness {
            f.witness = Some(BehaviorWitness {
                point: Point {
                    arguments: vec![json!("x")],
                    output: json!([]),
                },
                claimed_predicate_truth: true,
            });
        }
        let mut raw = review(vec![f]);
        raw.validate().unwrap();
        check_review_witnesses(&mut raw, &task(), &n("advisory"), "True", |_| async {
            panic!("invalid mode must not call Lean")
        })
        .await;
        let evidence = raw.findings[0].machine_witness.as_ref().unwrap();
        assert_eq!(evidence.status, WitnessStatus::Unchecked);
        assert_eq!(evidence.reason, "concrete_kind_with_structural_mode");
        assert_eq!(
            ReviewedSemantic::bind(raw, &context()).repair_route,
            RepairRoute::Unknown
        );
    }
}

#[test]
fn authority_reload_rejects_missing_legacy_and_unresolved_grounding() -> Result<()> {
    let task = PublicTask::new(
        "grounding-synthetic-linewrap",
        "Parse the\nmusic.",
        task().signature(),
        vec![],
    )?;
    let nlfp = n("advisory");
    let prompts = Prompts {
        encoder: n("encoder"),
        generator: n("generator"),
        decoder: n("decoder"),
    };
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let parent = PublicAuditReceipt::from_response(
        &input,
        &nlfp,
        SourceResponse {
            source: "def problem_spec : Prop := True".into(),
            ..Default::default()
        },
        None,
    )?;
    let authority = PublicCorrectionAuthority {
        review: review(vec![finding(Some(RepairGroundingStatus::Determined))]),
        public_support: json!({}),
    };
    authority.validate(&task, &nlfp, &parent)?;
    let child = PublicAuditReceipt::from_response_with_authority(
        &input,
        &nlfp,
        SourceResponse {
            source: "def problem_spec : Prop := (True)".into(),
            ..Default::default()
        },
        Some(&parent),
        Some(serde_json::from_value(serde_json::to_value(&authority)?)?),
    )?;
    let child_candidate = Candidate {
        nlfp: nlfp.clone(),
        spec: n(child.source.clone()),
    };
    let work =
        std::env::temp_dir().join(format!("grounding-linewrap-reload-{}", std::process::id()));
    parent.save(
        &work,
        &task,
        &Candidate {
            nlfp: nlfp.clone(),
            spec: n(parent.source.clone()),
        },
    )?;
    child.save(&work, &task, &child_candidate)?;
    let loaded = PublicAuditReceipt::load(&work, &task, &child_candidate, None)?;
    assert_eq!(loaded.source, child.source);
    assert_eq!(loaded.public_correction.unwrap().review, authority.review);
    std::fs::remove_dir_all(work)?;
    for (index, status) in [None, Some("missing"), Some("unresolved")]
        .into_iter()
        .enumerate()
    {
        let mut value = serde_json::to_value(&authority)?;
        if let Some(status) = status {
            value["review"]["findings"][0]["repair_grounding"]["status"] = json!(status);
        } else {
            value["review"]["findings"][0]
                .as_object_mut()
                .unwrap()
                .remove("repair_grounding");
        }
        let loaded: PublicCorrectionAuthority = serde_json::from_value(value)?;
        assert!(loaded.validate(&task, &nlfp, &parent).is_err());
        let work = std::env::temp_dir().join(format!(
            "v24-grounding-reload-{}-{index}",
            std::process::id()
        ));
        parent.save(
            &work,
            &task,
            &Candidate {
                nlfp: nlfp.clone(),
                spec: n(parent.source.clone()),
            },
        )?;
        let mut persisted: PublicAuditReceipt =
            serde_json::from_value(serde_json::to_value(&child)?)?;
        persisted.public_correction = Some(serde_json::from_value(serde_json::to_value(&loaded)?)?);
        persisted.save(&work, &task, &child_candidate)?;
        assert!(
            PublicAuditReceipt::load(&work, &task, &child_candidate, None).is_err(),
            "reload must reject rehashed undetermined correction authority"
        );
        std::fs::remove_dir_all(work)?;
        assert!(
            PublicAuditReceipt::from_response_with_authority(
                &input,
                &nlfp,
                SourceResponse {
                    source: parent.source.clone(),
                    ..Default::default()
                },
                Some(&parent),
                Some(loaded)
            )
            .is_err()
        );
    }
    Ok(())
}
