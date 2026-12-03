//! Workflow and persistence tests with injected local proof outcomes. These
//! establish control flow, not model efficacy or correctness of a mocked proof.
use super::*;
use std::cell::{Cell, RefCell};

fn fixture() -> (PublicTask, NonEmpty, &'static str) {
    (
        PublicTask::new(
            "witness-public",
            "Return the input unchanged.",
            "def implementation (xs : List Nat) : List Nat",
            vec![],
        )
        .unwrap(),
        n("Public interpretation only"),
        "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := f xs = xs",
    )
}
fn behavior() -> SemanticFinding {
    SemanticFinding {
        kind: SemanticFindingKind::ConcretePublicViolation,
        public_basis: "Return the input unchanged.".into(),
        source_evidence: "f xs = xs".into(),
        explanation: "The predicate allegedly accepts empty output for [1].".into(),
        repair_grounding: Some(RepairGrounding {
            status: RepairGroundingStatus::Determined,
            public_basis: "Return the input unchanged.".into(),
            semantic_delta: "Constrain output to equal the input.".into(),
            rationale: "Identity is explicitly requested (model judgment only).".into(),
        }),
        evidence_mode: Some(EvidenceMode::ConcreteBehavior),
        witness: Some(BehaviorWitness {
            point: Point {
                arguments: vec![json!([1])],
                output: json!([]),
            },
            claimed_predicate_truth: true,
        }),
        machine_witness: None,
    }
}
fn raw(findings: Vec<SemanticFinding>) -> SemanticReview {
    SemanticReview {
        status: SemanticReviewStatus::Violation,
        findings,
        correction: Some(
            "Invent an unsupported token table; also change the rejected helper.".into(),
        ),
        uncertainty: None,
    }
}
fn outcome(truth: Option<bool>) -> super::super::common::PointTruth {
    super::super::common::PointTruth {
        proven: truth.map(|truth| {
            (
                truth,
                Check {
                    ok: true,
                    definitive_rejection: false,
                    artifact: "injected-test-proof".into(),
                    diagnostic: "injected outcome".into(),
                    native: true,
                },
            )
        }),
        audit_receipt: "injected-local-test-journal.json".into(),
    }
}
async fn checked(mut review: SemanticReview, truth: Option<bool>) -> ReviewedSemantic {
    let (task, nlfp, source) = fixture();
    check_review_witnesses(&mut review, &task, &nlfp, source, |_| async move {
        Ok(outcome(truth))
    })
    .await;
    ReviewedSemantic::bind(
        review,
        &semantic_review_data(&task, &nlfp, source, json!({})),
    )
}

#[tokio::test]
async fn actual_review_workflow_refuted_confirmed_unresolved_and_noop_history() -> Result<()> {
    for (truth, status, count) in [
        (Some(false), WitnessStatus::Refuted, 0),
        (Some(true), WitnessStatus::Confirmed, 1),
        (None, WitnessStatus::Unchecked, 0),
    ] {
        let observation = checked(raw(vec![behavior()]), truth).await;
        assert_eq!(
            observation.review.findings[0]
                .machine_witness
                .as_ref()
                .unwrap()
                .status,
            status
        );
        let corrections = Cell::new(0);
        let reviews = Cell::new(0);
        let saved = RefCell::new(Vec::new());
        let source = n(fixture().2);
        let output = bounded_semantic_review(
            source.clone(),
            |_| {
                reviews.set(reviews.get() + 1);
                std::future::ready(Ok(observation.clone()))
            },
            |same, authority| {
                corrections.set(corrections.get() + 1);
                assert_eq!(authority.findings.len(), 1);
                assert!(authority.correction.is_none());
                assert_eq!(
                    authority.correction_instruction(),
                    PUBLIC_FINDINGS_CORRECTION_INSTRUCTION
                );
                std::future::ready(Ok(same))
            },
            |_, review, failure, attempted, previous| {
                assert!(failure.is_none());
                saved
                    .borrow_mut()
                    .push(json!({"observation":semantic_review_receipt_fields(review),
                "attempted":attempted,"previous":previous.map(NonEmpty::as_str)}));
                Ok(())
            },
        )
        .await?;
        assert_eq!(output, source);
        assert_eq!(corrections.get(), count);
        assert_eq!(reviews.get(), 1 + count);
        let history = saved.borrow();
        assert_eq!(history.len(), 1 + count);
        assert_eq!(
            history[0]["observation"]["review"]["findings"][0]["explanation"],
            behavior().explanation
        );
        assert_eq!(
            history[0]["observation"]["original_model_review"]["findings"][0]["explanation"],
            behavior().explanation
        );
        assert!(
            history[0]["observation"]["original_model_review"]["findings"][0]["machine_witness"]
                .is_null()
        );
        assert_eq!(
            history[0]["observation"]["machine_witnesses"][0]["status"],
            serde_json::to_value(status)?
        );
        assert_eq!(history[0]["observation"]["original_status"], "violation");
        assert_ne!(history[0]["observation"]["effective_status"], "pass");
        if count == 1 {
            assert_eq!(history[1]["previous"], source.as_str());
            assert_eq!(history[1]["attempted"], true);
            assert_eq!(history[1]["observation"]["effective_status"], "violation");
        }
    }
    Ok(())
}

#[tokio::test]
async fn mixed_review_retains_only_independent_structural_authority() -> Result<()> {
    let mut structural = behavior();
    structural.kind = SemanticFindingKind::UnconnectedWitness;
    structural.evidence_mode = Some(EvidenceMode::StructuralOmission);
    structural.witness = None;
    structural.explanation = "Independent structural omission (synthetic fixture).".into();
    let observation = checked(raw(vec![behavior(), structural.clone()]), Some(false)).await;
    assert_eq!(
        observation.effective_status,
        SemanticReviewStatus::Violation
    );
    let corrections = Cell::new(0);
    let reviews = Cell::new(0);
    bounded_semantic_review(
        n(fixture().2),
        |_| {
            reviews.set(reviews.get() + 1);
            std::future::ready(Ok(observation.clone()))
        },
        |source, authority| {
            corrections.set(corrections.get() + 1);
            assert_eq!(authority.findings, vec![structural]);
            assert!(authority.correction.is_none());
            std::future::ready(Ok(source))
        },
        |_, _, _, _, _| Ok(()),
    )
    .await?;
    assert_eq!(corrections.get(), 1);
    assert_eq!(reviews.get(), 2);
    assert_eq!(observation.review.findings.len(), 2);
    Ok(())
}

#[tokio::test]
async fn global_budget_missing_legacy_invalid_literals_and_checker_errors_are_explicit() {
    let (task, nlfp, source) = fixture();
    let mut legacy = behavior();
    legacy.evidence_mode = None;
    legacy.witness = None;
    let mut invalid = behavior();
    invalid.witness.as_mut().unwrap().point.output = json!({"lean":"by trivial"});
    let mut review = raw(vec![legacy, invalid, behavior(), behavior()]);
    let calls = Cell::new(0);
    check_review_witnesses(&mut review, &task, &nlfp, source, |_| {
        calls.set(calls.get() + 1);
        std::future::ready(Err(anyhow::anyhow!("simulated timeout/checker error")))
    })
    .await;
    assert_eq!(calls.get(), 1);
    let reasons: Vec<_> = review
        .findings
        .iter()
        .map(|f| &f.machine_witness.as_ref().unwrap().reason)
        .collect();
    assert_eq!(reasons[0], "missing_witness");
    assert!(reasons[1].starts_with("invalid_point:"));
    assert!(reasons[2].starts_with("checker_error:"));
    assert_eq!(reasons[3], "global_review_witness_budget_exhausted");
    assert!(
        review
            .findings
            .iter()
            .all(|f| f.machine_witness.as_ref().unwrap().status == WitnessStatus::Unchecked)
    );
    let bound = ReviewedSemantic::bind(
        review,
        &semantic_review_data(&task, &nlfp, source, json!({})),
    );
    assert_eq!(bound.effective_status, SemanticReviewStatus::Unknown);
    assert_eq!(
        bound.correction_status,
        ReviewCorrectionStatus::NoVerifiedBehaviorAuthority
    );
}

#[tokio::test]
#[ignore = "real local Lean only, zero API; run inside required 24G systemd scope"]
async fn public_balanced_group_real_lean_witness_gate() -> Result<()> {
    const CHILD: &str = "NLSPEC_V23_PUBLIC_LEAN_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let mut command = tokio::process::Command::new(std::env::current_exe()?);
        command
            .args([
                "--exact",
                "bridge::bridge::witness_tests::public_balanced_group_real_lean_witness_gate",
                "--ignored",
                "--nocapture",
            ])
            .env_clear()
            .env(CHILD, "1")
            .env("OPENAI_BASE", "http://127.0.0.1:1/v1")
            .env("OPENAI_KEY", "offline-not-a-secret")
            .kill_on_drop(true);
        for key in ["PATH", "HOME", "ELAN_HOME", "RUSTUP_HOME"] {
            if let Some(value) = std::env::var_os(key) {
                command.env(key, value);
            }
        }
        let output =
            tokio::time::timeout(std::time::Duration::from_secs(240), command.output()).await??;
        ensure!(
            output.status.success(),
            "{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return Ok(());
    }
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let work = std::env::temp_dir().join(format!("v23-public-lean-{}", std::process::id()));
    std::fs::create_dir_all(&work)?;
    let circuit = crate::runtime::circuit::Circuit::open(&work, Default::default()).await?;
    std::fs::create_dir_all(work.join("output"))?;
    let llm = crate::runtime::llm::LlmClient::from_environment_with_limit(
        &work,
        &work.join("output"),
        "offline-fixture",
        circuit,
        1,
    )
    .await?;
    let runtime = Runtime::new(llm, project, work.join("lean-work")).await?;
    // Public equations from PUBLIC_FAILURE_AUDIT.md, with the independent
    // whole-sequence guard. No historical artifact or hidden reference is read.
    let corrected = r#"
noncomputable section
open Classical
def oneGroupAux : List Char → Nat → Prop
  | [], _ => False
  | c :: cs, depth =>
    if c = '(' then oneGroupAux cs (depth + 1)
    else if c = ')' then
      depth > 0 ∧ (if depth = 1 then cs = [] else oneGroupAux cs (depth - 1))
    else False
def balanced : List Char → Nat → Bool
  | [], depth => depth == 0
  | c :: cs, depth =>
    if c = '(' then balanced cs (depth + 1)
    else if c = ')' then depth > 0 && balanced cs (depth - 1)
    else false
def problem_spec (f : String → List String) (s : String) : Prop :=
  if balanced s.toList 0 then
    (∀ g ∈ f s, oneGroupAux g.toList 0) ∧ String.join (f s) = s
  else True
"#;
    let predecessor = corrected.replace(
        "if balanced s.toList 0 then",
        "if s.toList = [] ∨ oneGroupAux s.toList 0 then",
    );
    let task = PublicTask::new(
        "public-balanced-synthetic",
        "Return complete balanced groups in order.",
        "def implementation (s : String) : List String",
        vec![n("import CleverImports")],
    )?;
    let nlfp = n("Complete groups concatenate to the balanced input.");
    for (source, output, claim, expected) in [
        (
            corrected,
            json!(["(())", "()"]),
            false,
            WitnessStatus::Refuted,
        ),
        (corrected, json!([]), false, WitnessStatus::Confirmed),
        (
            predecessor.as_str(),
            json!([]),
            true,
            WitnessStatus::Confirmed,
        ),
    ] {
        let mut finding = behavior();
        finding.public_basis = task.natural_language().into();
        finding.repair_grounding.as_mut().unwrap().public_basis = task.natural_language().into();
        finding.source_evidence = "else True".into();
        finding.witness = Some(BehaviorWitness {
            point: Point {
                arguments: vec![json!("(())()")],
                output,
            },
            claimed_predicate_truth: claim,
        });
        let mut review = raw(vec![finding]);
        check_review_witnesses(&mut review, &task, &nlfp, source, |point| {
            let runtime = &runtime;
            let task = &task;
            async move {
                runtime
                    .point_truth_with_receipt(&support(task), source, &point, false)
                    .await
            }
        })
        .await;
        let evidence = review.findings[0].machine_witness.as_ref().unwrap();
        ensure!(
            evidence.status == expected,
            "expected {expected:?}, got {evidence:?}; artifacts {}",
            work.display()
        );
        assert!(evidence.audit_receipt.as_ref().unwrap().exists());
        let bound = ReviewedSemantic::bind(
            review,
            &semantic_review_data(&task, &nlfp, source, json!({})),
        );
        assert_eq!(
            bound.effective_status,
            if expected == WitnessStatus::Refuted {
                SemanticReviewStatus::Unknown
            } else {
                SemanticReviewStatus::Violation
            }
        );
    }
    println!(
        "public balanced-group real Lean: 3 witnesses, 0 API calls; artifacts {}",
        work.display()
    );
    Ok(())
}

#[tokio::test]
async fn confirmed_authority_reload_binds_all_hashes_and_no_fallback_bypass() -> Result<()> {
    let (task, nlfp, source) = fixture();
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
            source: source.into(),
            ..Default::default()
        },
        None,
    )?;
    let confirmed = checked(raw(vec![behavior()]), Some(true)).await;
    let authority = PublicCorrectionAuthority {
        review: actionable_review(&confirmed.review),
        public_support: json!({}),
    };
    let serialized = serde_json::to_vec(&authority)?;
    let loaded: PublicCorrectionAuthority = serde_json::from_slice(&serialized)?;
    loaded.validate(&task, &nlfp, &parent)?;
    for field in [
        "source_sha256",
        "public_sha256",
        "nlfp_sha256",
        "witness_sha256",
    ] {
        let mut value = serde_json::to_value(&loaded)?;
        value["review"]["findings"][0]["machine_witness"][field] = json!("stale");
        assert!(
            serde_json::from_value::<PublicCorrectionAuthority>(value)?
                .validate(&task, &nlfp, &parent)
                .is_err()
        );
    }
    for truth in [Some(false), None] {
        let observation = checked(raw(vec![behavior()]), truth).await;
        // Even directly passing the unfiltered original review cannot bypass the
        // correction-authority validation through the missing-instruction path.
        let mut original = observation.review;
        original.correction = None;
        let authority = PublicCorrectionAuthority {
            review: original,
            public_support: json!({}),
        };
        let loaded: PublicCorrectionAuthority =
            serde_json::from_slice(&serde_json::to_vec(&authority)?)?;
        assert!(loaded.validate(&task, &nlfp, &parent).is_err());
        assert!(
            PublicAuditReceipt::from_response_with_authority(
                &input,
                &nlfp,
                SourceResponse {
                    source: source.into(),
                    ..Default::default()
                },
                Some(&parent),
                Some(loaded)
            )
            .is_err()
        );
    }
    let mut quote = confirmed.review;
    quote.findings[0].public_basis = "invented public mapping".into();
    assert_eq!(
        ReviewedSemantic::bind(
            quote,
            &semantic_review_data(&task, &nlfp, source, json!({}))
        )
        .effective_status,
        SemanticReviewStatus::Unknown
    );
    Ok(())
}
