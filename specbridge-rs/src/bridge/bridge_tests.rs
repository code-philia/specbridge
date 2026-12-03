use super::*;

#[test]
fn paper_test_inputs_reject_model_outputs_and_bad_types() -> Result<()> {
    let desc = crate::interop::TypeDesc::function(
        vec![crate::interop::TypeExpr::Int],
        crate::interop::TypeExpr::Bool,
    );
    let good: InputProposals = serde_json::from_value(json!({
        "positive_inputs": [[0]], "negative_inputs": [[1]]
    }))?;
    good.validate_for(&desc, 1, 1)?;
    assert!(
        serde_json::from_value::<InputProposals>(json!({
            "positive_inputs": [[0]], "negative_inputs": [[1]],
            "positive": [{"arguments":[0],"output":true}]
        }))
        .is_err()
    );
    let bad: InputProposals = serde_json::from_value(json!({
        "positive_inputs": [["wrong"]], "negative_inputs": [[1]]
    }))?;
    assert!(bad.validate_for(&desc, 1, 1).is_err());
    Ok(())
}

#[test]
fn intent_alignment_consensus_retains_disagreement_as_unknown() {
    let verdict = |value| Alignment {
        equivalent: Judgment::Known(value),
        explanation: "bounded source trace".into(),
    };
    assert!(matches!(
        Alignment::consensus(verdict(true), verdict(true), "two judges"),
        Evidence::Pass { .. }
    ));
    assert!(matches!(
        Alignment::consensus(verdict(false), verdict(false), "two judges"),
        Evidence::Fail { .. }
    ));
    assert!(matches!(
        Alignment::consensus(verdict(true), verdict(false), "two judges"),
        Evidence::Unknown { .. }
    ));
    assert!(matches!(
        Alignment::consensus(
            Alignment {
                equivalent: Judgment::Unknown(()),
                explanation: "unclear".into()
            },
            verdict(true),
            "two judges"
        ),
        Evidence::Unknown { .. }
    ));
    assert!(matches!(
        Alignment::challenged_consensus(
            verdict(true),
            verdict(true),
            Some(verdict(false)),
            "challenge"
        ),
        Evidence::Unknown { .. }
    ));
    assert!(matches!(
        Alignment::challenged_consensus(
            verdict(true),
            verdict(true),
            Some(verdict(true)),
            "challenge"
        ),
        Evidence::Pass { .. }
    ));
    assert!(matches!(
        Alignment::challenged_consensus(verdict(true), verdict(true), None, "challenge"),
        Evidence::Unknown { .. }
    ));
}

#[test]
fn forward_source_admission_uses_public_safety_and_schema_only() -> Result<()> {
    let unguarded_pair = "def problem_spec := implementation numbers threshold = true ↔ ∃ i j : Fin numbers.length, i ≠ j ∧ |numbers[i] - numbers[j]| < threshold";
    let space_filter = "def problem_spec := let groups := (paren_string.split (fun c => c = ' ')).filter (· ≠ \"\"); implementation paren_string = groups.map count_max_paren_depth";
    for source in [unguarded_pair, space_filter] {
        // The same source admission is used by initial candidates and every repair.
        for _ in 0..3 {
            validate_final_candidate_source(source)?;
        }
    }
    assert!(validate_final_candidate_source("def other := True").is_err());
    assert!(validate_final_candidate_source("def problem_spec := by sorry").is_err());
    Ok(())
}

#[test]
fn public_vacuity_diagnosis_remains_actionable_without_reference_veto() -> Result<()> {
    let task: PublicTask = serde_json::from_value(json!({
        "id":"clever_0",
        "natural_language":"Check if in given list of numbers, are any two numbers closer to each other than given threshold.",
        "signature":"def implementation (numbers : List Rat) (threshold : Rat) : Bool",
        "supporting_definitions":["import CleverImports"]
    }))?;
    let source = "def problem_spec := numbers.length > 1 → (implementation numbers threshold = true ↔ ∃ i j : Fin numbers.length, i ≠ j ∧ |numbers[i] - numbers[j]| < threshold)";
    let nlfp = NonEmpty::new("Every list is in scope; no length guard")?;
    let data = semantic_review_data(&task, &nlfp, source, json!({}));
    let finding = SemanticFinding {
        kind: SemanticFindingKind::VacuousTautology,
        public_basis: task.natural_language().into(),
        source_evidence: "numbers.length > 1 →".into(),
        explanation: "A singleton has no pair, yet the source permits true.".into(),
        repair_grounding: Some(RepairGrounding {
            status: RepairGroundingStatus::Determined,
            public_basis: task.natural_language().into(),
            semantic_delta: "Remove the unstated length guard".into(),
            rationale: "The public question applies to the supplied list.".into(),
        }),
        evidence_mode: Some(EvidenceMode::StructuralOmission),
        witness: None,
        machine_witness: None,
    };
    let observation = ReviewedSemantic::bind(
        SemanticReview {
            status: SemanticReviewStatus::Violation,
            findings: vec![finding],
            correction: Some("Remove the guard".into()),
            uncertainty: None,
        },
        &data,
    );
    assert_eq!(observation.repair_route, RepairRoute::CorrectBounded);
    let readiness = readiness::candidate_readiness(&data, Some(&observation))?;
    assert!(readiness.blocks_complete_candidate());
    validate_final_candidate_source(&source.replace("numbers.length > 1 → ", ""))?;
    Ok(())
}

#[test]
fn generation_input_excludes_task_reference_and_fixed_cases() -> Result<()> {
    let task: PublicTask = serde_json::from_value(json!({
        "id":"clever_0",
        "natural_language":"Any two close numbers?",
        "signature":"def implementation (numbers : List Rat) (threshold : Rat) : Bool",
        "supporting_definitions":["import Imports.AllImports"]
    }))?;
    let prompts = Prompts {
        encoder: NonEmpty::new("Public encoder")?,
        generator: NonEmpty::new("Public generator")?,
        decoder: NonEmpty::new("Public decoder")?,
    };
    let value = serde_json::to_value(GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    })?;
    assert_eq!(
        value
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect::<Vec<_>>(),
        vec!["prompts", "skills", "task"]
    );
    assert!(value.get("reference_spec").is_none() && value.get("fixed").is_none());
    Ok(())
}

fn protocol_spec_response(context: &Value, source: &str) -> Value {
    let mut audit = if context["previous_public_audit"].is_object() {
        context["previous_public_audit"].clone()
    } else {
        let clauses = context["public_clauses"]
            .as_array()
            .expect("supplied public ledger");
        json!({
            "coverage":clauses.iter().map(|c| json!({
                "clause_id":c["id"],"kind":"obligation",
                "nlfp_statement":c["text"],"interpretation":c["text"],
                "clarification":null,"source_excerpt":source
            })).collect::<Vec<_>>(),
            "constraints":[{"kind":"output","placement":"output_relation",
                "clause_ids":[clauses[0]["id"]],"justification":"The supplied public obligation determines this output relation.",
                "source_excerpt":source,"authority":"public"}],
            "inventory_complete":true
        })
    };
    audit["context_sha256"] = context["audit_context_sha256"].clone();
    audit["previous_source_sha256"] = context["previous_source_sha256"].clone();
    for key in ["coverage", "constraints"] {
        for row in audit[key].as_array_mut().unwrap() {
            row["source_excerpt"] = json!(source);
        }
    }
    json!({"source":source,"audit":audit})
}
fn protocol_context(input: &GenerationInput<'_>, nlfp: &NonEmpty) -> Result<Value> {
    Ok(
        json!({"public_clauses":public_clauses(input.task.natural_language()),
        "audit_context_sha256":json_sha256(&(input, nlfp))?,
        "previous_source_sha256":null,"previous_public_audit":null}),
    )
}
fn save_protocol_candidate(
    work: &std::path::Path,
    input: GenerationInput<'_>,
    candidate: &Candidate,
) -> Result<PublicAuditReceipt> {
    let context = protocol_context(&input, &candidate.nlfp)?;
    let spec: Spec =
        serde_json::from_value(protocol_spec_response(&context, candidate.spec.as_str()))?;
    validate_spec_source(&spec.source)?;
    validate_audit(
        &spec.source,
        &spec.audit,
        &public_clauses(input.task.natural_language()),
        context["audit_context_sha256"].as_str().unwrap(),
        None,
    )?;
    let receipt = PublicAuditReceipt::new(&input, &candidate.nlfp, &spec.source, spec.audit, None)?;
    receipt.save(work, input.task, candidate)?;
    Ok(receipt)
}

#[tokio::test]
async fn feedback_workers_bound_overlap_order_results_and_drain_errors() -> Result<()> {
    use std::sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    };
    let active = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let events = Mutex::new(Vec::new());
    let first_wave = tokio::sync::Barrier::new(FEEDBACK_CASE_CONCURRENCY);
    let results = feedback_cases(21, |index| {
        let (active, peak, events, first_wave) = (&active, &peak, &events, &first_wave);
        async move {
            let current = active.fetch_add(1, Ordering::SeqCst) + 1;
            peak.fetch_max(current, Ordering::SeqCst);
            events.lock().unwrap().push((index, "reference"));
            if index < FEEDBACK_CASE_CONCURRENCY {
                first_wave.wait().await;
            }
            for _ in 0..(21 - index) {
                tokio::task::yield_now().await;
            }
            events.lock().unwrap().push((index, "candidate"));
            active.fetch_sub(1, Ordering::SeqCst);
            if index == 1 || index == 10 {
                anyhow::bail!("case-{index} audit.json");
            }
            Ok(index)
        }
    })
    .await;
    assert_eq!(peak.load(Ordering::SeqCst), 8);
    assert_eq!(active.load(Ordering::SeqCst), 0);
    assert_eq!(results.len(), 21);
    for (index, result) in results.into_iter().enumerate() {
        if index == 1 || index == 10 {
            assert_eq!(
                result.unwrap_err().to_string(),
                format!("case-{index} audit.json")
            );
        } else {
            assert_eq!(result?, index);
        }
        let events = events.lock().unwrap();
        let stages: Vec<_> = events
            .iter()
            .filter(|(i, _)| *i == index)
            .map(|(_, stage)| *stage)
            .collect();
        assert_eq!(stages, ["reference", "candidate"]);
    }
    let completions: Vec<_> = events
        .lock()
        .unwrap()
        .iter()
        .filter(|(_, stage)| *stage == "candidate")
        .map(|(i, _)| *i)
        .collect();
    assert_ne!(completions, (0..21).collect::<Vec<_>>());
    Ok(())
}

#[tokio::test]
async fn feedback_workers_cancel_all_inflight_futures() {
    use std::{
        future::{Future, pending, poll_fn},
        sync::atomic::{AtomicUsize, Ordering},
        task::Poll,
    };
    struct Active<'a>(&'a AtomicUsize);
    impl Drop for Active<'_> {
        fn drop(&mut self) {
            self.0.fetch_sub(1, Ordering::SeqCst);
        }
    }
    let active = AtomicUsize::new(0);
    {
        let mut feedback = Box::pin(feedback_cases(20, |_| async {
            active.fetch_add(1, Ordering::SeqCst);
            let _guard = Active(&active);
            pending::<Result<()>>().await
        }));
        poll_fn(|cx| {
            assert!(feedback.as_mut().poll(cx).is_pending());
            Poll::Ready(())
        })
        .await;
        assert_eq!(active.load(Ordering::SeqCst), 8);
    }
    assert_eq!(active.load(Ordering::SeqCst), 0);
}

#[tokio::test]
async fn feedback_workers_handle_empty_and_small_suites() {
    for count in [0, 1, 3, 8, 9, 16] {
        let results = feedback_cases(count, |index| async move { Ok(index) }).await;
        assert_eq!(
            results.into_iter().collect::<Result<Vec<_>>>().unwrap(),
            (0..count).collect::<Vec<_>>()
        );
    }
}

#[test]
fn bridge_feedback_keeps_unknowns_and_later_disagreements_in_full_receipt() -> Result<()> {
    let evidence = feedback_result(
        vec![json!({"case_id":"proved-later","candidate_checked":"candidate-proof.json"})],
        vec![json!({"case_id":"unknown-first","candidate_point_audit":"unknown-proof.json"})],
        vec![json!({"case_id":"disagreement-later","candidate_checked":"opposite-proof.json"})],
    )?;
    let Evidence::Fail { receipt, evidence } = evidence else {
        anyhow::bail!("a proved disagreement must take precedence over UNKNOWN")
    };
    let receipt: Value = serde_json::from_str(receipt.as_str())?;
    assert_eq!(receipt["checked"][0]["case_id"], "proved-later");
    assert_eq!(receipt["unresolved"][0]["case_id"], "unknown-first");
    assert_eq!(receipt["disagreements"][0]["case_id"], "disagreement-later");
    assert!(evidence.as_str().contains("opposite-proof.json"));

    let unknown = feedback_result(
        vec![json!({"case_id":"proved"})],
        vec![json!({"case_id":"unknown","point_audit":"point.json"})],
        vec![],
    )?;
    let Evidence::Unknown { reason } = unknown else {
        anyhow::bail!("unresolved cases must remain UNKNOWN")
    };
    assert!(reason.as_str().contains("proved"));
    assert!(reason.as_str().contains("point.json"));

    let pass = feedback_result(vec![json!({"case_id":"proved"})], vec![], vec![])?;
    assert!(matches!(pass, Evidence::Pass { .. }));
    Ok(())
}

// Synthetic infrastructure fixtures only; no dataset answers or judge rationale.
fn label_disagreement_fixture(positive: bool, reference_checked: bool) -> FeedbackCase {
    let point = Point {
        arguments: vec![json!(42)],
        output: json!(42),
    };
    point_disagreement(
        &TestCase {
            id: n(if positive {
                "positive-proposal"
            } else {
                "negative-proposal"
            }),
            positive,
            input_output: n(serde_json::to_string(&point).unwrap()),
        },
        &point,
        !positive,
        Check {
            ok: true,
            definitive_rejection: false,
            artifact: format!("candidate-{}.json", !positive),
            diagnostic: "ordinary checked proof of the candidate proposition".into(),
            native: false,
        },
        std::path::Path::new(if positive {
            "negative-proof-audit.json"
        } else {
            "positive-proof-audit.json"
        }),
        reference_checked.then(
            || json!({"checked":"reference-proof.json","point_audit":"reference-audit.json"}),
        ),
    )
}

#[test]
fn public_candidate_proofs_do_not_certify_model_labels_or_authorize_repair() -> Result<()> {
    let mut unresolved = vec![];
    for positive in [true, false] {
        let FeedbackCase::Unresolved(case) = label_disagreement_fixture(positive, false) else {
            anyhow::bail!("neither polarity of candidate proof certifies a public label")
        };
        assert_eq!(case["expected"], positive);
        assert_eq!(case["proved"], !positive);
        assert_eq!(case["case"]["positive"], positive);
        assert_eq!(case["point"], json!({"arguments":[42],"output":42}));
        assert!(case["reference"].is_null());
        assert!(
            case["reason"]
                .as_str()
                .unwrap()
                .contains("not a semantic counterexample")
        );
        assert!(
            case["label_source"]
                .as_str()
                .unwrap()
                .contains("unverified public model")
        );
        unresolved.push(case);
    }
    // A model label without a successful candidate proof is unresolved too.
    unresolved.push(json!({"case_id":"model-only", "reason":"candidate point proof unresolved; failed search is not FALSE", "candidate_point_audit":"search-unknown.json", "reference":null}));
    let evidence = feedback_result(
        vec![json!({"case_id":"checked-later","candidate_checked":"agreement.json"})],
        unresolved.clone(),
        vec![],
    )?;
    let Evidence::Unknown { reason } = &evidence else {
        anyhow::bail!("public label conflicts must remain UNKNOWN")
    };
    let transcript: Value =
        serde_json::from_str(reason.as_str().split_once("retained: ").unwrap().1)?;
    assert_eq!(transcript["unresolved"], json!(unresolved));
    assert_eq!(transcript["checked"][0]["case_id"], "checked-later");
    assert_eq!(
        transcript["unresolved"][0]["candidate_point_audit"],
        "negative-proof-audit.json"
    );
    assert_eq!(
        transcript["unresolved"][1]["candidate_point_audit"],
        "positive-proof-audit.json"
    );
    assert_eq!(
        transcript["unresolved"][2]["candidate_point_audit"],
        "search-unknown.json"
    );
    assert!(transcript["disagreements"].as_array().unwrap().is_empty());
    let feedback = Feedback {
        alignment: Evidence::NotAttempted {
            reason: n("independent alignment excluded"),
        },
        compilation: Evidence::NotAttempted {
            reason: n("test feedback"),
        },
        computable: Some(evidence),
        canonical: None,
    };
    let serialized = serde_json::to_value(&feedback)?;
    let restored: Feedback = serde_json::from_value(serialized.clone())?;
    assert_eq!(restored, feedback);
    assert_eq!(serde_json::to_value(&restored)?, serialized);
    assert!(validate_repair_feedback(&restored).is_err());
    Ok(())
}

#[test]
fn reference_checked_counterexamples_keep_failure_receipts_and_repair_eligibility() -> Result<()> {
    let mut disagreements = vec![];
    for positive in [false, true] {
        let FeedbackCase::Disagreement(case) = label_disagreement_fixture(positive, true) else {
            anyhow::bail!("a separately checked matching reference label remains authoritative")
        };
        assert_eq!(case["expected"], positive);
        assert_eq!(case["proved"], !positive);
        assert_eq!(case["reference"]["checked"], "reference-proof.json");
        assert_eq!(case["reference"]["point_audit"], "reference-audit.json");
        disagreements.push(case);
    }
    let evidence = feedback_result(
        vec![],
        vec![json!({"case_id":"earlier-unknown","candidate_point_audit":"unknown.json"})],
        disagreements.clone(),
    )?;
    let Evidence::Fail { receipt, .. } = &evidence else {
        anyhow::bail!("verified counterexamples take precedence over UNKNOWN")
    };
    let transcript: Value = serde_json::from_str(receipt.as_str())?;
    assert_eq!(transcript["disagreements"], json!(disagreements));
    assert_eq!(transcript["unresolved"][0]["case_id"], "earlier-unknown");
    let feedback = Feedback {
        alignment: Evidence::NotAttempted {
            reason: n("no independent alignment"),
        },
        compilation: Evidence::NotAttempted {
            reason: n("point comparison"),
        },
        computable: Some(evidence),
        canonical: None,
    };
    let restored: Feedback = serde_json::from_value(serde_json::to_value(&feedback)?)?;
    assert_eq!(restored, feedback);
    validate_repair_feedback(&restored)?;
    Ok(())
}

#[test]
fn alignment_tristate_is_explicit_and_survives_evidence_roundtrip() -> Result<()> {
    for (value, expected) in [
        (json!(true), "pass"),
        (json!(false), "fail"),
        (Value::Null, "unknown"),
    ] {
        let alignment: Alignment = serde_json::from_value(
            json!({"equivalent":value,"explanation":"judgment with context"}),
        )?;
        alignment.validate()?;
        let evidence = alignment.into_evidence("heuristic not kernel");
        let wire = serde_json::to_value(&evidence)?;
        assert_eq!(wire["status"], expected);
        let restored: Evidence = serde_json::from_value(wire.clone())?;
        assert_eq!(serde_json::to_value(restored)?, wire);
    }
    for invalid in [
        json!({"explanation":"missing"}),
        json!({"equivalent":"unknown","explanation":"x"}),
        json!({"equivalent":0,"explanation":"x"}),
        json!({"equivalent":null,"explanation":"x","extra":true}),
    ] {
        assert!(serde_json::from_value::<Alignment>(invalid).is_err());
    }
    let empty: Alignment = serde_json::from_value(json!({"equivalent":null,"explanation":" "}))?;
    assert!(empty.validate().is_err());
    Ok(())
}

#[test]
fn complete_reviewed_support_is_generic_and_excludes_private_task_sources() -> Result<()> {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    // Arbitrary reference and ID-independent library closure: no per-task helper list.
    let ctx = reference_context(
        &repo,
        &["import CleverImports".into()],
        "PRIVATE_REFERENCE_SENTINEL",
    )?;
    let module = ctx["reviewed_module_sources"][0]["source"]
        .as_str()
        .unwrap();
    for symbol in [
        "fibonacci_non_computable",
        "fibonacci_non_computable_4",
        "balanced_paren_non_computable",
        "romanToDecimalAux",
        "evalArith_precedence",
        "digit_sum",
    ] {
        assert!(
            module.contains(symbol),
            "missing transitive/imported helper {symbol}"
        );
    }
    assert!(module.contains("| base0 : fibonacci_non_computable 0 0"));
    assert!(module.contains("| base1 : fibonacci_non_computable 1 1"));
    assert!(!module.contains("PRIVATE_REFERENCE_SENTINEL"));
    assert!(!module.contains("sample_problems:") && !module.contains("-- #test"));
    assert_eq!(ctx["reference_specification"], "PRIVATE_REFERENCE_SENTINEL");
    assert_eq!(ctx["unresolved_imports"], json!([]));
    let core = ctx["core_dependency_sources"][0]["source"]
        .as_str()
        .expect("pinned Lean core source context");
    assert_eq!(
        ctx["core_dependency_sources"][0]["module"],
        "Init.Data.Char.Basic"
    );
    assert!(core.contains("def isAlpha (c : Char) : Bool :=\n  c.isUpper || c.isLower"));
    assert!(core.contains("c.val ≥ 65 && c.val ≤ 90"));
    assert!(core.contains("c.val ≥ 97 && c.val ≤ 122"));
    let ctx = reference_context(
        &repo,
        &["import CleverDataset.proved.problem_55\nimport ../../private".into()],
        "spec",
    )?;
    assert_eq!(ctx["reviewed_module_sources"], json!([]));
    assert_eq!(ctx["unresolved_imports"].as_array().unwrap().len(), 2);
    // Do not silently omit missing support or replace it with guessed definitions.
    assert!(
        reference_context(
            std::path::Path::new("/nonexistent-nlspec-fixture"),
            &["import CleverImports".into()],
            "spec"
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn support_comment_removal_preserves_code_strings_characters_and_nested_dependencies() -> Result<()>
{
    let source = "import Mathlib\n/- hidden /- nested -/ metadata -/\ndef helper' := \"/- literal -- string -/\"\ndef c := '\"'\ndef d := '/'\ndef x := 1 -- private example\ndef y := helper'\n";
    let stripped = without_lean_comments(source)?;
    assert!(stripped.contains("def helper' := \"/- literal -- string -/\""));
    assert!(stripped.contains("def c := '\"'"));
    assert!(stripped.contains("def d := '/'"));
    assert!(stripped.contains("def y := helper'"));
    assert!(!stripped.contains("metadata") && !stripped.contains("private example"));
    assert!(without_lean_comments("/- unterminated").is_err());
    Ok(())
}

#[test]
fn dataset_reference_extraction_keeps_local_contract_and_never_impl_or_proof() -> Result<()> {
    use crate::datasets::{RepositoryRoots, load_improved_private_reference};
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let roots = RepositoryRoots::new(
        repo.join("clever/src/lean4/human_eval"),
        repo.join("clever-improving/CleverDataset/ImprovedMickey"),
        repo.join("verina/datasets/verina"),
    );
    for id in [
        "clever_55",
        "clever_79",
        "clever_93",
        "clever_20",
        "clever_17",
        "clever_157",
    ] {
        let reference = load_improved_private_reference(&roots, id)?;
        for required in ["def precondition", "def postcondition", "def problem_spec"] {
            assert!(
                reference.contains(required),
                "incomplete Spec block for {id}"
            );
        }
        for private in [
            "namespace Impl",
            "namespace Proof",
            "def implementation",
            "theorem correctness",
            "private lemma",
        ] {
            assert!(
                !reference.contains(private),
                "private implementation/proof escaped for {id}"
            );
        }
        let context = reference_context(&repo, &["import CleverImports".into()], &reference)?;
        assert_eq!(context["reference_specification"], reference);
        assert!(
            !context["reviewed_module_sources"]
                .to_string()
                .contains("def problem_spec")
        );
        if id == "clever_55" {
            assert!(reference.contains("fibonacci_non_computable n result"));
            assert!(!reference.contains("inductive fibonacci_non_computable"));
            assert!(
                context["reviewed_module_sources"]
                    .to_string()
                    .contains("inductive fibonacci_non_computable")
            );
        }
    }
    Ok(())
}

#[test]
fn fixed_label_diagnostics_keep_unknown_separate_from_opposite_proof() {
    let path = std::path::Path::new("fixture-fixed-diagnostics.json");
    let point_audit = std::path::Path::new("fixture-exact-point-audit.json");
    let unknown = fixed_label_evidence(None, true, path, point_audit);
    assert!(matches!(unknown, Evidence::Unknown { .. }));
    assert!(
        serde_json::to_string(&unknown)
            .unwrap()
            .contains("fixture-fixed-diagnostics.json")
    );
    assert!(
        serde_json::to_string(&unknown)
            .unwrap()
            .contains("fixture-exact-point-audit.json")
    );
    for (proven, proposed, status) in [
        (true, true, "pass"),
        (false, false, "pass"),
        (false, true, "fail"),
        (true, false, "fail"),
    ] {
        let evidence = fixed_label_evidence(
            Some((
                proven,
                Check {
                    ok: true,
                    definitive_rejection: false,
                    artifact: "checked-reference-proof.json".into(),
                    diagnostic: "checked point".into(),
                    native: false,
                },
            )),
            proposed,
            path,
            point_audit,
        );
        let evidence = serde_json::to_value(evidence).unwrap();
        assert_eq!(evidence["status"], status);
        assert_eq!(evidence["receipt"], "checked-reference-proof.json");
        if status == "fail" {
            assert!(
                evidence["evidence"]
                    .as_str()
                    .unwrap()
                    .contains("fixture-exact-point-audit.json")
            );
        }
    }
}

#[test]
fn fixed_recovery_accumulates_unknown_and_wrong_polarity_without_relabeling() -> Result<()> {
    let first = json!({"attempt":0,"artifact":"first.json","cases":[
        {"point":{"arguments":[0],"output":0},"proposed_positive":false,"reference_evidence":{"status":"fail","receipt":"opposite-proof"}},
        {"point":{"arguments":[1],"output":1},"proposed_positive":true,"reference_evidence":{"status":"unknown","reason":"search exhausted"}},
        {"point":{"arguments":[2],"output":2},"proposed_positive":true,"reference_evidence":{"status":"pass","receipt":"checked"}}
    ]});
    let error = preparation_failure(&first, &previous_preparation(None), "labels not admitted");
    let previous = previous_preparation(Some(&format!("{error:#}")));
    let wrapped = previous_preparation(Some(&format!("{error:#}: transient transport")));
    assert_eq!(
        wrapped["rejected_proposals"],
        previous["rejected_proposals"]
    );
    assert_eq!(previous["rejected_proposals"].as_array().unwrap().len(), 2);
    assert_eq!(previous["cases"], first["cases"]);
    assert_eq!(
        previous["checked_proposals"],
        json!([{"point":{"arguments":[2],"output":2},"proposed_positive":true}])
    );
    for points in [
        json!({"positive":[{"arguments":[1],"output":1}],"negative":[]}),
        json!({"positive":[],"negative":[{"arguments":[0],"output":0}]}),
    ] {
        assert!(validate_revised_points(&serde_json::from_value(points)?, &previous).is_err());
    }
    let revised: Points = serde_json::from_value(
        json!({"positive":[{"arguments":[2],"output":2}],"negative":[{"arguments":[0],"output":3}]}),
    )?;
    validate_revised_points(&revised, &previous)?;
    // An intervening schema/API failure cannot erase earlier rejected proposals.
    let second_error = preparation_failure(
        &json!({"attempt":1,"cases":[]}),
        &previous,
        "proposal schema exhausted",
    );
    let second = previous_preparation(Some(&format!("{second_error:#}")));
    assert_eq!(second["rejected_proposals"], previous["rejected_proposals"]);
    assert_eq!(second["checked_proposals"], previous["checked_proposals"]);
    assert_eq!(first["cases"][0]["proposed_positive"], false);
    assert_eq!(first["cases"][1]["reference_evidence"]["status"], "unknown");
    assert_eq!(
        previous_preparation(Some("unstructured old error"))["last_error"],
        "unstructured old error"
    );
    Ok(())
}

#[tokio::test]
async fn semantic_review_transient_transport_propagates_to_task_retry() -> Result<()> {
    for retryable in [false, true] {
        let saved = std::sync::atomic::AtomicUsize::new(0);
        let source = n("safe source");
        let result = bounded_semantic_review(
            source.clone(),
            |_| async move {
                Err::<ReviewedSemantic, _>(
                    rig_agent::completion::PromptError::Report(
                        rig_core::error::ErrorReport::new(
                            rig_core::error::ErrorKind::Http,
                            "offline transport",
                        )
                        .with_retryable(retryable),
                    )
                    .into(),
                )
            },
            |_, _| async { anyhow::bail!("correction must not run") },
            |_, _, _, _, _| {
                saved.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                Ok(())
            },
        )
        .await;
        assert_eq!(saved.load(std::sync::atomic::Ordering::SeqCst), 1);
        if retryable {
            assert!(crate::runtime::llm::retryable_task_error(
                &result.unwrap_err()
            ));
        } else {
            assert_eq!(result?, source);
        }
    }
    Ok(())
}

#[test]
fn semantic_correction_history_and_ledger_modes() -> Result<()> {
    for compile_first in [false, true] {
        for missing_mode in 0..3 {
            let missing = missing_mode == 1;
            for noop in [false, true] {
                let (task, prompts, mut candidate) = provenance_fixture()?;
                let input = GenerationInput {
                    task: &task,
                    prompts: &prompts,
                    skills: &[],
                };
                let work = audit_test_work();
                let original = PublicAuditReceipt::from_response(
                    &input,
                    &candidate.nlfp,
                    SourceResponse {
                        source: candidate.spec.as_str().into(),
                        audit: (missing_mode == 0).then(|| {
                            serde_json::to_value(protocol_audit(&input, &candidate).unwrap())
                                .unwrap()
                        }),
                        ..Default::default()
                    },
                    None,
                )?;
                original.save(&work, &task, &candidate)?;
                let mut parent = original;
                if compile_first {
                    candidate.spec = n(format!("{}\n", candidate.spec.as_str()));
                    let mut audit = protocol_audit(&input, &candidate)?;
                    audit.previous_source_sha256 = Some(parent.source_sha256.clone());
                    let repaired = PublicAuditReceipt::new(
                        &input,
                        &candidate.nlfp,
                        candidate.spec.as_str(),
                        audit,
                        Some(&parent),
                    )?;
                    repaired.save(&work, &task, &candidate)?;
                    parent = repaired;
                }
                let authority = PublicCorrectionAuthority {
                    review: SemanticReview {
                        status: SemanticReviewStatus::Violation,
                        findings: vec![SemanticFinding {
                            kind: SemanticFindingKind::VacuousTautology,
                            public_basis: "Retain every input item".into(),
                            source_evidence: "f xs = xs".into(),
                            explanation:
                                "Synthetic bound public finding for provenance testing only.".into(),
                            repair_grounding: Some(RepairGrounding {
                                status: RepairGroundingStatus::Determined,
                                public_basis: "Retain every input item".into(),
                                semantic_delta: "Retain all input items in the result.".into(),
                                rationale: "Synthetic public model judgment for receipt tests."
                                    .into(),
                            }),
                            evidence_mode: None,
                            witness: None,
                            machine_witness: None,
                        }],
                        correction: None,
                        uncertainty: None,
                    },
                    public_support: json!({}),
                };
                let loaded = correction_predecessor(
                    &work,
                    &input,
                    &candidate.nlfp,
                    candidate.spec.as_str(),
                )?;
                assert_eq!(json_sha256(&loaded)?, json_sha256(&parent)?);
                let mut audit = protocol_audit(&input, &candidate)?;
                audit.previous_source_sha256 = Some(parent.source_sha256.clone());
                audit.coverage[0].interpretation =
                    "Revised against the cited public obligation".into();
                let source = if noop {
                    candidate.spec.as_str().to_owned()
                } else {
                    format!("{}\n-- corrected source", candidate.spec.as_str())
                };
                let response = || SourceResponse {
                    source: source.clone(),
                    audit: (!missing).then(|| serde_json::to_value(&audit).unwrap()),
                    ..Default::default()
                };
                let compile = PublicAuditReceipt::from_response(
                    &input,
                    &candidate.nlfp,
                    response(),
                    Some(&parent),
                )?;
                if !missing {
                    assert_eq!(compile.audit_status, AuditStatus::Unresolved);
                }
                let mut invalid_authority = PublicCorrectionAuthority {
                    review: authority.review.clone(),
                    public_support: json!({}),
                };
                invalid_authority.review.findings[0].public_basis =
                    "Invented public requirement".into();
                assert!(
                    PublicAuditReceipt::from_response_with_authority(
                        &input,
                        &candidate.nlfp,
                        response(),
                        Some(&loaded),
                        Some(invalid_authority)
                    )
                    .is_err()
                );
                assert!(
                    PublicAuditReceipt::from_response_with_authority(
                        &input,
                        &candidate.nlfp,
                        response(),
                        None,
                        Some(PublicCorrectionAuthority {
                            review: authority.review.clone(),
                            public_support: json!({})
                        })
                    )
                    .is_err()
                );
                let receipt = PublicAuditReceipt::from_response_with_authority(
                    &input,
                    &candidate.nlfp,
                    response(),
                    Some(&loaded),
                    Some(authority),
                )?;
                assert_eq!(
                    receipt.previous_source_sha256,
                    Some(parent.source_sha256.clone())
                );
                assert_eq!(receipt.previous_audit_sha256, Some(json_sha256(&parent)?));
                assert_eq!(
                    receipt.audit_status,
                    if missing {
                        AuditStatus::Missing
                    } else {
                        AuditStatus::StructurallyValidated
                    }
                );
                assert_eq!(receipt.nlfp_sha256, parent.nlfp_sha256);
                assert_eq!(receipt.nlfp_provenance, "original_advisory_not_regenerated");
                candidate.spec = n(source);
                receipt.save(&work, &task, &candidate)?;
                persist_repair_attempt(&work, &parent, &receipt)?;
                let exact =
                    PublicAuditReceipt::read(&receipt_path(&work, &task, &candidate, &receipt)?)?;
                assert!(exact.public_correction.is_some());
                PublicAuditReceipt::load(&work, &task, &candidate, Some(&parent.context_sha256))?;
                std::fs::remove_file(receipt_path(
                    &work,
                    &task,
                    &Candidate {
                        nlfp: candidate.nlfp.clone(),
                        spec: n(parent.source.clone()),
                    },
                    &parent,
                )?)?;
                assert!(PublicAuditReceipt::load(&work, &task, &candidate, None).is_err());
                std::fs::remove_dir_all(work)?;
            }
        }
    }
    Ok(())
}

fn provenance_fixture() -> Result<(PublicTask, Prompts, Candidate)> {
    Ok((
        PublicTask::new(
            "public-protocol",
            "Retain every input item; preserve their order.\n",
            "def implementation (xs : List Nat) : List Nat",
            vec![],
        )?,
        Prompts {
            encoder: n("encoder advice only"),
            generator: n("generator advice only"),
            decoder: n("decoder advice only"),
        },
        Candidate {
            nlfp: n("Return exactly the supplied list, preserving items and order."),
            spec: n(
                "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := f xs = xs",
            ),
        },
    ))
}
fn protocol_audit(input: &GenerationInput<'_>, candidate: &Candidate) -> Result<SemanticAudit> {
    let context = protocol_context(input, &candidate.nlfp)?;
    Ok(
        serde_json::from_value::<Spec>(protocol_spec_response(&context, candidate.spec.as_str()))?
            .audit,
    )
}
fn audit_test_work() -> std::path::PathBuf {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    std::env::temp_dir().join(format!(
        "nlspec-public-audit-{}-{}-{}",
        std::process::id(),
        crate::runtime::circuit::now_ms(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ))
}
fn receipt_path(
    work: &std::path::Path,
    task: &PublicTask,
    candidate: &Candidate,
    receipt: &PublicAuditReceipt,
) -> Result<std::path::PathBuf> {
    Ok(
        PublicAuditReceipt::directory(work, task, candidate)?.join(format!(
            "{}-{}.json",
            receipt.context_sha256,
            json_sha256(receipt)?
        )),
    )
}

#[test]
fn public_clause_split_retains_all_bytes_and_stable_exact_ids() {
    for text in [
        "\n Retain λ; preserve order!\nKeep duplicates.\n  ",
        "No punctuation",
        "A.B?C!D;E\nF",
        "  \n",
    ] {
        let clauses = public_clauses(text);
        assert_eq!(clauses, public_clauses(text));
        assert_eq!(
            clauses.iter().map(|c| c.text.as_str()).collect::<String>(),
            text
        );
        let mut end = 0;
        for (i, c) in clauses.iter().enumerate() {
            assert_eq!(c.id, format!("public-clause-{:04}", i + 1));
            assert_eq!(c.start_byte, end);
            assert_eq!(c.text, text[c.start_byte..c.end_byte]);
            end = c.end_byte;
        }
        assert_eq!(end, text.len());
    }
}

#[test]
fn public_audit_requires_typed_coverage_without_missing_duplicate_or_invented_ids() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let audit = protocol_audit(&input, &candidate)?;
    let clauses = public_clauses(task.natural_language());
    let hash = json_sha256(&(&input, &candidate.nlfp))?;
    let check =
        |a: &SemanticAudit| validate_audit(candidate.spec.as_str(), a, &clauses, &hash, None);
    check(&audit)?;
    let mut invalid_authority = serde_json::to_value(&audit)?;
    invalid_authority["constraints"][0]["authority"] = json!("selected_skill");
    assert!(serde_json::from_value::<SemanticAudit>(invalid_authority).is_err());
    assert!(serde_json::from_value::<Spec>(json!({"source":candidate.spec})).is_err());
    assert!(serde_json::from_value::<Spec>(json!({"source":candidate.spec,"audit":null})).is_err());
    for mutation in 0..5 {
        let mut bad = audit.clone();
        match mutation {
            0 => {
                bad.coverage.pop();
            }
            1 => {
                bad.coverage[1] = bad.coverage[0].clone();
            }
            2 => {
                bad.coverage[1].clause_id = "invented-clause".into();
            }
            3 => {
                bad.context_sha256 = "0".repeat(64);
            }
            _ => {
                bad.inventory_complete = false;
            }
        }
        assert!(check(&bad).is_err(), "mutation {mutation}");
    }
    let mut stale = audit.clone();
    stale.previous_source_sha256 = Some(sha256(b"unrelated predecessor")?);
    assert!(check(&stale).is_err());
    Ok(())
}

#[test]
fn public_audit_separates_descriptive_domain_guards_and_unresolved_input_assertions() -> Result<()>
{
    let (_, prompts, _) = provenance_fixture()?;
    let task = PublicTask::new(
        "public-guard-protocol",
        "If the input list is nonempty, retain every input item; preserve their order.",
        "def implementation (xs : List Nat) : List Nat",
        vec![],
    )?;
    let candidate = Candidate {
        nlfp: n("Under the explicit nonempty guard return the supplied list."),
        spec: n(
            "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := xs ≠ [] → f xs = xs",
        ),
    };
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let original = protocol_audit(&input, &candidate)?;
    let clauses = public_clauses(task.natural_language());
    let hash = json_sha256(&(&input, &candidate.nlfp))?;
    let check =
        |a: &SemanticAudit| validate_audit(candidate.spec.as_str(), a, &clauses, &hash, None);
    let mut audit = original.clone();
    audit.constraints.push(IntroducedConstraint {
        kind: ConstraintKind::Input,
        placement: Placement::Guard,
        clause_ids: vec![audit.coverage[0].clause_id.clone()],
        justification: "The public clause explicitly conditions the output obligation on a nonempty input list.".into(),
        source_excerpt: "xs ≠ [] →".into(),
        authority: Authority::Public,
    });
    audit.coverage[0].kind = ClauseKind::ExplicitGuard;
    check(&audit)?; // Structural provenance review, not a semantic proof.
    audit.coverage[0].clarification = Some("An independent unstated output convention remains open; it does not change the explicit nonempty guard.".into());
    check(&audit)?; // Unrelated uncertainty must not remove a public guard's authority.
    audit.coverage[0].clarification = None;
    audit.constraints[1].placement = Placement::AssertedInput;
    assert!(check(&audit).is_err());
    audit.coverage[0].kind = ClauseKind::DescriptiveDomain;
    assert!(check(&audit).is_err());
    audit.constraints[1].placement = Placement::Guard;
    // Preserve v27's structural policy, not a new linguistic classifier:
    // descriptive/obligation coverage may support a public guard, but may
    // not be promoted to an asserted obligation or unresolved input grammar.
    check(&audit)?;
    audit.coverage[0].kind = ClauseKind::Obligation;
    check(&audit)?;
    audit.coverage[0].kind = ClauseKind::DescriptiveDomain;
    audit.constraints[1].authority = Authority::UnresolvedInterpretation;
    audit.coverage[0].clarification =
        Some("What input domain does the public contract actually require?".into());
    assert!(check(&audit).is_err());
    audit.constraints[1].authority = Authority::Public;
    audit.coverage[0].kind = ClauseKind::Ambiguity;
    assert!(check(&audit).is_err());
    audit.coverage[0].kind = ClauseKind::ExplicitGuard;
    audit.constraints[1].clause_ids = vec!["public-signature".into()];
    assert!(
        check(&audit).is_err(),
        "a total type does not supply a precondition"
    );
    for ids in [
        vec![],
        vec!["learned-skill-id".into()],
        vec!["invented-clause".into()],
    ] {
        let mut bad = original.clone();
        bad.constraints[0].clause_ids = ids;
        assert!(check(&bad).is_err());
    }
    let mut bad = original.clone();
    bad.constraints[0].justification = "  ".into();
    assert!(check(&bad).is_err());
    // Boundary ambiguity can be surfaced without inventing input validity.
    let mut unresolved = original;
    unresolved.coverage[0].kind = ClauseKind::Ambiguity;
    assert!(check(&unresolved).is_err());
    unresolved.coverage[0].clarification =
        Some("Which boundary interpretation is intended by the public wording?".into());
    unresolved.constraints[0].authority = Authority::UnresolvedInterpretation;
    check(&unresolved)?;
    Ok(())
}

#[test]
fn public_audit_excerpts_must_exist_outside_comments() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let mut audit = protocol_audit(&input, &candidate)?;
    let source = format!(
        "{}\n-- imaginary_helper\n/- imaginary_helper /- nested -/ -/",
        candidate.spec.as_str()
    );
    let clauses = public_clauses(task.natural_language());
    let hash = json_sha256(&(&input, &candidate.nlfp))?;
    audit.coverage[0].source_excerpt = "imaginary_helper".into();
    assert!(validate_audit(&source, &audit, &clauses, &hash, None).is_err());
    audit.coverage[0].source_excerpt = "f xs = xs".into();
    audit.constraints[0].source_excerpt = "imaginary_helper".into();
    assert!(validate_audit(&source, &audit, &clauses, &hash, None).is_err());
    audit.constraints[0].source_excerpt = "f xs = xs".into();
    validate_audit(&source, &audit, &clauses, &hash, None)?;
    Ok(())
}

/// Match evidence only, never rewrite source or claim semantic equivalence.
fn excerpt_match_fixture(source: &str, excerpt: &str) -> Result<bool> {
    Ok(source_excerpt_matches(
        source,
        &without_lean_comments(source)?,
        excerpt,
    ))
}

#[test]
fn public_excerpt_whitespace_runs_preserve_tokens_and_opaque_literal_bytes() -> Result<()> {
    for (source, excerpt) in [
        ("f  xs\n =\t xs", "f xs = xs"),
        ("f xs = xs", "f\t\r\nxs  =\nxs"),
        ("∀ x : Nat,\n  f x = x", "∀ x : Nat, f x = x"),
        ("f\n  \"a  b\"", "f \"a  b\""),
        ("f\n  \"a\\\"  b\"", "f \"a\\\"  b\""),
        ("f\n  '\u{03bb}'", "f '\u{03bb}'"),
        ("f\n  ' '", "f ' '"),
        (r"f  '\t'", r"f '\t'"),
        (r"f  '\''", r"f '\''"),
        ("f\n  «a  b»", "f «a  b»"),
        ("f\n  x'", "f x'"),
        ("f'\n  x''", "f' x''"),
        ("f\n  \"a\n\nb\"", "f \"a\n\nb\""),
    ] {
        assert!(
            excerpt_match_fixture(source, excerpt)?,
            "{source:?} / {excerpt:?}"
        );
    }
    for (source, excerpt) in [
        ("f \"a  b\"", "f \"a b\""),
        ("f \"a b\"", "f \"a  b\""),
        ("f \"a\n\nb\"", "f \"a\nb\""),
        ("f \"a\\\"  b\"", "f \"a\\\" b\""),
        ("f ' '", "f '\t'"),
        (r"f '\t'", "f ' '"),
        ("f '\u{03bb}'", "f '\u{03bc}'"),
        ("f «a  b»", "f «a b»"),
        ("f «a b»", "f «a  b»"),
        ("f x'", "f x"),
        ("f x''", "f x'"),
        ("x y", "xy"),
        ("xy", "x y"),
        ("x\ny", "xy"),
        ("longName\n y", "Name y"),
        ("f x<=y", "f x< =y"),
        ("f x < = y", "f x <= y"),
        ("f\u{00a0}x", "f x"),
        ("f\u{200b}x", "f x"),
    ] {
        assert!(
            !excerpt_match_fixture(source, excerpt)?,
            "{source:?} / {excerpt:?}"
        );
    }
    Ok(())
}

#[test]
fn public_excerpt_unsupported_quoting_is_exact_only_and_comments_are_barriers() -> Result<()> {
    for source in [
        r##"f r#"a  b"#"##,
        r###"f r##"a  b"##"###,
        r#"f s!"a  {x}""#,
        "f x'a'",
    ] {
        assert!(excerpt_tokens(source).is_none());
        assert!(excerpt_match_fixture(source, source)?);
        assert!(!excerpt_match_fixture(
            source,
            &source.replacen(' ', "\n  ", 1)
        )?);
    }
    assert!(!excerpt_match_fixture(
        r##"f r#"a  b"#"##,
        r##"f r#"a b"#"##
    )?);
    for (source, excerpt) in [
        ("-- f  x\ndef other := True", "f x"),
        ("/- f  x /- nested -/ -/\ndef other := True", "f x"),
        ("f /- x -/ y", "f y"),
        ("f -- comment\n y", "f y"),
        ("f /- a  b -/ y", "f /- a b -/ y"),
        ("-- f x", "-- f x"),
        ("/- f x -/", "/- f x -/"),
        ("/- outer /- inner -/ -/", "/- outer /- inner -/ -/"),
        ("f x", "  \n\t"),
        ("f x", ""),
        (r##"r#"-- f x"#"##, "-- f x"),
    ] {
        assert!(
            !excerpt_match_fixture(source, excerpt)?,
            "{source:?} / {excerpt:?}"
        );
    }
    // Real code after a comment can match; text existing only in comments cannot.
    assert!(excerpt_match_fixture("/- f y -/\nf  x", "f x")?);
    assert!(excerpt_match_fixture(
        "f\n \"-- a  b /- literal -/\"",
        "f \"-- a  b /- literal -/\""
    )?);
    Ok(())
}

fn assert_spec_feedback(error: anyhow::Error, expected: SpecIssue) {
    let local = format!("{error:#}");
    let error = with_validation_feedback(
        error.context("UNTRUSTED_MODEL_REFERENCE_SENTINEL"),
        ValidationFeedback::new("invalid_specification", "static fallback only"),
    );
    let actual = error
        .downcast_ref::<ValidationFeedback>()
        .expect("typed recovery metadata");
    assert_eq!(format!("{actual:?}"), format!("{:?}", expected.feedback()));
    assert!(!format!("{actual:?}").contains("UNTRUSTED_MODEL_REFERENCE_SENTINEL"));
    assert_eq!(actual.to_string(), "model output validation failed");
    assert!(
        format!("{error:#}").contains(&local),
        "local causes stay in the audit/error chain"
    );
}

#[test]
fn public_validation_feedback_codes_are_fixed_unique_and_never_raw_diagnostics() {
    let mut codes = BTreeSet::new();
    for (issue, code) in [
        (SpecIssue::SourceSafety, "spec_source_safety"),
        (SpecIssue::SourceSchema, "spec_source_schema"),
        (SpecIssue::AuditSchema, "spec_audit_schema"),
        (SpecIssue::ClauseCoverage, "spec_clause_coverage"),
        (SpecIssue::SourceExcerpt, "spec_source_excerpt_absent"),
        (SpecIssue::ContextBinding, "spec_context_binding"),
        (SpecIssue::PredecessorBinding, "spec_predecessor_binding"),
        (
            SpecIssue::InputAuthority,
            "spec_unsupported_input_authority",
        ),
        (SpecIssue::SemanticLedger, "spec_repair_semantic_ledger"),
    ] {
        assert!(codes.insert(code));
        let error = issue
            .check(false, "UNTRUSTED_MODEL_REFERENCE_SENTINEL")
            .unwrap_err();
        let feedback = error.downcast_ref::<ValidationFeedback>().unwrap();
        let metadata = format!("{feedback:?}");
        assert!(metadata.contains(&format!("code: {code:?}")), "{metadata}");
        assert!(!metadata.contains("UNTRUSTED_MODEL_REFERENCE_SENTINEL"));
        assert!(format!("{error:#}").contains("UNTRUSTED_MODEL_REFERENCE_SENTINEL"));
        assert!(issue.check(true, "unused").is_ok());
    }
}

#[test]
fn public_validation_feedback_categories_propagate_without_dynamic_recovery_text() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let audit = protocol_audit(&input, &candidate)?;
    let clauses = public_clauses(task.natural_language());
    let hash = json_sha256(&(&input, &candidate.nlfp))?;
    let check =
        |a: &SemanticAudit| validate_audit(candidate.spec.as_str(), a, &clauses, &hash, None);
    for (mutation, expected) in [
        (0, SpecIssue::AuditSchema),
        (1, SpecIssue::ClauseCoverage),
        (2, SpecIssue::SourceExcerpt),
        (3, SpecIssue::ContextBinding),
        (4, SpecIssue::PredecessorBinding),
        (5, SpecIssue::InputAuthority),
        (6, SpecIssue::ClauseCoverage),
        (7, SpecIssue::ClauseCoverage),
    ] {
        let mut bad = audit.clone();
        match mutation {
            0 => bad.inventory_complete = false,
            1 => {
                bad.coverage.pop();
            }
            2 => bad.coverage[0].source_excerpt = "UNTRUSTED_MODEL_REFERENCE_SENTINEL".into(),
            3 => bad.context_sha256 = "UNTRUSTED_MODEL_REFERENCE_SENTINEL".into(),
            4 => bad.previous_source_sha256 = Some("UNTRUSTED_MODEL_REFERENCE_SENTINEL".into()),
            5 => {
                bad.constraints[0].kind = ConstraintKind::Input;
                bad.constraints[0].placement = Placement::Guard;
                bad.constraints[0].clause_ids = vec!["public-signature".into()];
            }
            6 => bad.coverage[1] = bad.coverage[0].clone(),
            _ => bad.coverage[0].clause_id = "UNTRUSTED_MODEL_REFERENCE_SENTINEL".into(),
        }
        assert_spec_feedback(check(&bad).unwrap_err(), expected);
    }
    assert_spec_feedback(
        validate_spec_source("def unrelated : Prop := True").unwrap_err(),
        SpecIssue::SourceSchema,
    );
    assert_spec_feedback(
        validate_spec_source("def problem_spec : Prop := by sorry").unwrap_err(),
        SpecIssue::SourceSafety,
    );
    let source_hash = sha256(candidate.spec.as_str().as_bytes())?;
    let mut repaired = audit.clone();
    repaired.previous_source_sha256 = Some(source_hash.clone());
    repaired.coverage[0].interpretation = "UNTRUSTED_MODEL_REFERENCE_SENTINEL".into();
    assert_spec_feedback(
        validate_audit(
            candidate.spec.as_str(),
            &repaired,
            &clauses,
            &hash,
            Some((&source_hash, &audit)),
        )
        .unwrap_err(),
        SpecIssue::SemanticLedger,
    );
    // Untyped errors also get only the caller's fixed fallback, never raw text.
    let error = with_validation_feedback(
        anyhow::anyhow!("UNTRUSTED_MODEL_REFERENCE_SENTINEL"),
        SpecIssue::AuditSchema.feedback(),
    );
    assert_eq!(
        format!("{:?}", error.downcast_ref::<ValidationFeedback>().unwrap()),
        format!("{:?}", SpecIssue::AuditSchema.feedback())
    );
    // Missing/unknown schema fields still fail deserialization before validation.
    for response in [
        json!({"source":candidate.spec}),
        json!({"source":candidate.spec,"audit":audit,"extra":"untrusted"}),
    ] {
        assert!(serde_json::from_value::<Spec>(response).is_err());
    }
    Ok(())
}

#[test]
fn public_whitespace_audit_reload_retains_exact_source_hash_and_all_evidence() -> Result<()> {
    let (task, prompts, mut candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let original_source = candidate.spec.clone();
    let audit = protocol_audit(&input, &candidate)?;
    candidate.spec = n(candidate
        .spec
        .as_str()
        .replace("f xs = xs", "f\n  xs\t =  xs"));
    let context = json_sha256(&(&input, &candidate.nlfp))?;
    validate_audit(
        candidate.spec.as_str(),
        &audit,
        &public_clauses(task.natural_language()),
        &context,
        None,
    )?;
    let work = audit_test_work();
    let receipt = PublicAuditReceipt::new(
        &input,
        &candidate.nlfp,
        candidate.spec.as_str(),
        audit,
        None,
    )?;
    receipt.save(&work, &task, &candidate)?;
    let path = receipt_path(&work, &task, &candidate, &receipt)?;
    let bytes = std::fs::read(&path)?;
    let loaded = PublicAuditReceipt::load(&work, &task, &candidate, Some(&context))?;
    assert_eq!(
        serde_json::to_value(&loaded)?,
        serde_json::to_value(&receipt)?
    );
    assert_eq!(std::fs::read(&path)?, bytes);
    assert_eq!(
        loaded.source_sha256,
        sha256(candidate.spec.as_str().as_bytes())?
    );
    assert_ne!(
        loaded.source_sha256,
        sha256(original_source.as_str().as_bytes())?
    );
    assert_eq!(
        loaded.public_clauses,
        public_clauses(task.natural_language())
    );
    assert_eq!(
        loaded.audit.as_ref().unwrap().coverage.len(),
        loaded.public_clauses.len()
    );
    // A whitespace-equivalent source is NOT the same source identity/sidecar.
    let original = Candidate {
        nlfp: candidate.nlfp.clone(),
        spec: original_source,
    };
    assert!(PublicAuditReceipt::load(&work, &task, &original, Some(&context)).is_err());
    // v12 never silently consumes a v11 receipt as current provenance.
    let mut old = receipt;
    old.revision = "rust-native-bridge/public-clause-audit-v11".into();
    crate::runtime::circuit::atomic_json(&path, &old)?;
    assert!(PublicAuditReceipt::load(&work, &task, &candidate, Some(&context)).is_err());
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn public_audit_mechanical_repair_binds_predecessor_and_keeps_semantic_ledger() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let original = protocol_audit(&input, &candidate)?;
    let mut context = protocol_context(&input, &candidate.nlfp)?;
    let previous_hash = sha256(candidate.spec.as_str().as_bytes())?;
    context["previous_source_sha256"] = json!(previous_hash);
    context["previous_public_audit"] = json!(original);
    let repaired =
        "def problem_spec (f : List Nat → List Nat) (items : List Nat) : Prop := f items = items";
    let response: Spec = serde_json::from_value(protocol_spec_response(&context, repaired))?;
    let clauses = public_clauses(task.natural_language());
    let hash = json_sha256(&(&input, &candidate.nlfp))?;
    let check = |a: &SemanticAudit| {
        validate_audit(
            repaired,
            a,
            &clauses,
            &hash,
            Some((&previous_hash, &original)),
        )
    };
    check(&response.audit)?;
    for change in 0..6 {
        let mut bad = response.audit.clone();
        match change {
            0 => {
                bad.previous_source_sha256 = None;
            }
            1 => {
                bad.previous_source_sha256 = Some(sha256(b"stale source")?);
            }
            2 => {
                bad.context_sha256 = sha256(b"stale context")?;
            }
            3 => {
                bad.coverage[0].interpretation = "A new output convention".into();
            }
            4 => {
                bad.coverage[0].nlfp_statement = "Silently rewritten NLFP".into();
            }
            _ => {
                bad.constraints[0].justification = "A different semantic justification".into();
            }
        }
        assert!(check(&bad).is_err(), "change {change}");
    }
    // An unchanged failed source is still a valid repair emission, not a
    // schema error, successful compilation, or invitation for extra retries.
    let noop: Spec =
        serde_json::from_value(protocol_spec_response(&context, candidate.spec.as_str()))?;
    validate_audit(
        &noop.source,
        &noop.audit,
        &clauses,
        &hash,
        Some((&previous_hash, &original)),
    )?;
    Ok(())
}

#[test]
fn public_audit_receipts_are_immutable_deduplicated_and_reload_rejects_stale_context() -> Result<()>
{
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = || GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let work = audit_test_work();
    assert!(PublicAuditReceipt::load(&work, &task, &candidate, None).is_err());
    let original = save_protocol_candidate(&work, input(), &candidate)?;
    let original_path = receipt_path(&work, &task, &candidate, &original)?;
    let original_bytes = std::fs::read(&original_path)?;
    let evidence = String::from_utf8(original_bytes.clone())?;
    assert!(!evidence.contains(candidate.nlfp.as_str()));
    assert!(!evidence.contains(prompts.encoder.as_str()));
    assert!(!evidence.contains(prompts.generator.as_str()));
    assert!(!evidence.contains(prompts.decoder.as_str()));
    original.save(&work, &task, &candidate)?;
    let mut other_audit = original.audit.clone().unwrap();
    other_audit.coverage[0].source_excerpt = "f xs = xs".into();
    let other = PublicAuditReceipt::new(
        &input(),
        &candidate.nlfp,
        candidate.spec.as_str(),
        other_audit,
        None,
    )?;
    other.save(&work, &task, &candidate)?;
    assert_eq!(std::fs::read(&original_path)?, original_bytes);
    assert_eq!(
        std::fs::read_dir(PublicAuditReceipt::directory(&work, &task, &candidate)?)?.count(),
        2
    );
    // Interrupted atomic writes are not committed receipts.
    std::fs::write(
        PublicAuditReceipt::directory(&work, &task, &candidate)?.join("0000.tmp-interrupted"),
        b"{",
    )?;
    let loaded =
        PublicAuditReceipt::load(&work, &task, &candidate, Some(&original.context_sha256))?;
    assert_eq!(
        json_sha256(&loaded)?,
        std::cmp::min(json_sha256(&original)?, json_sha256(&other)?)
    );
    assert!(PublicAuditReceipt::load(&work, &task, &candidate, Some(&"0".repeat(64))).is_err());
    let stale_nlfp = Candidate {
        nlfp: n("different NLFP"),
        spec: candidate.spec.clone(),
    };
    assert!(PublicAuditReceipt::load(&work, &task, &stale_nlfp, None).is_err());
    let stale_source = Candidate {
        nlfp: candidate.nlfp.clone(),
        spec: n(format!("{}\n", candidate.spec.as_str())),
    };
    assert!(PublicAuditReceipt::load(&work, &task, &stale_source, None).is_err());
    // A renamed/tampered receipt cannot silently certify a different context.
    let chosen_path = receipt_path(&work, &task, &candidate, &loaded)?;
    let mut tampered = serde_json::to_value(&loaded)?;
    tampered["context_sha256"] = json!("0".repeat(64));
    crate::runtime::circuit::atomic_json(&chosen_path, &tampered)?;
    assert!(PublicAuditReceipt::load(&work, &task, &candidate, None).is_err());
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn public_audit_reload_requires_actual_predecessor_receipt_and_preserved_meaning() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = || GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let work = audit_test_work();
    let original = save_protocol_candidate(&work, input(), &candidate)?;
    let mut context = protocol_context(&input(), &candidate.nlfp)?;
    context.as_object_mut().unwrap().extend(
        prior_audit_evidence(Some(&original))?
            .as_object()
            .unwrap()
            .clone(),
    );
    assert_eq!(
        context["previous_public_audit"],
        serde_json::to_value(&original.audit)?
    );
    assert_eq!(context["prior_audit_status"], "structurally_validated");
    let repaired = Candidate {
        nlfp: candidate.nlfp.clone(),
        spec: n(
            "def problem_spec (f : List Nat → List Nat) (items : List Nat) : Prop := f items = items",
        ),
    };
    let spec: Spec =
        serde_json::from_value(protocol_spec_response(&context, repaired.spec.as_str()))?;
    let receipt = PublicAuditReceipt::new(
        &input(),
        &repaired.nlfp,
        &spec.source,
        spec.audit,
        Some(&original),
    )?;
    receipt.save(&work, &task, &repaired)?;
    PublicAuditReceipt::load(&work, &task, &repaired, None)?;
    let parent_path = receipt_path(&work, &task, &candidate, &original)?;
    std::fs::remove_file(&parent_path)?;
    assert!(PublicAuditReceipt::load(&work, &task, &repaired, None).is_err());
    original.save(&work, &task, &candidate)?;
    let child_path = receipt_path(&work, &task, &repaired, &receipt)?;
    std::fs::remove_file(&child_path)?;
    let mut altered = receipt.audit.clone().unwrap();
    altered.coverage[0].interpretation = "Invented replacement meaning".into();
    let altered = PublicAuditReceipt::new(
        &input(),
        &repaired.nlfp,
        repaired.spec.as_str(),
        altered,
        Some(&original),
    )?;
    altered.save(&work, &task, &repaired)?;
    let unresolved = PublicAuditReceipt::load(&work, &task, &repaired, None)?;
    assert_eq!(unresolved.audit_status, AuditStatus::Unresolved);
    assert_eq!(unresolved.audit_reason_code, "spec_repair_semantic_ledger");
    assert!(unresolved.audit.is_none());
    assert_eq!(
        unresolved.raw_public_audit.as_ref().unwrap()["coverage"][0]["interpretation"],
        "Invented replacement meaning"
    );
    assert_eq!(unresolved.source, repaired.spec.as_str());
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn auxiliary_failures_retain_same_core_source_and_lossless_warning_provenance() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let context = protocol_context(&input, &candidate.nlfp)?;
    let good = protocol_spec_response(&context, candidate.spec.as_str());
    for case in 0..12 {
        let mut response = good.clone();
        let (status, reason) = match case {
            0 => {
                response.as_object_mut().unwrap().remove("audit");
                (AuditStatus::Missing, "audit_missing")
            }
            1 => {
                response["audit"] = Value::Null;
                (AuditStatus::Unresolved, "spec_audit_schema")
            }
            2 => {
                response["audit"] = json!({"partial":"PUBLIC_AUX_ONLY_SENTINEL"});
                (AuditStatus::Unresolved, "spec_audit_schema")
            }
            3 => {
                response["audit"]["context_sha256"] = json!("stale-public-context");
                (AuditStatus::Unresolved, "spec_context_binding")
            }
            4 => {
                response["audit"]["previous_source_sha256"] = json!("invented-predecessor");
                (AuditStatus::Unresolved, "spec_predecessor_binding")
            }
            5 => {
                response["audit"]["coverage"][0]["source_excerpt"] =
                    json!("PUBLIC_AUX_ONLY_SENTINEL");
                (AuditStatus::Unresolved, "spec_source_excerpt_absent")
            }
            6 => {
                response["audit"]["constraints"][0]["kind"] = json!("input");
                response["audit"]["constraints"][0]["placement"] = json!("guard");
                response["audit"]["constraints"][0]["clause_ids"] = json!(["public-signature"]);
                (AuditStatus::Unresolved, "spec_unsupported_input_authority")
            }
            7 => {
                response["audit"]["coverage"] = json!([]);
                (AuditStatus::Unresolved, "spec_clause_coverage")
            }
            8 => {
                response["audit"]["inventory_complete"] = json!(false);
                (AuditStatus::Unresolved, "spec_audit_schema")
            }
            9 => {
                response["audit"] = json!("x".repeat(MAX_AUDIT_BYTES * 2));
                (AuditStatus::Unresolved, "spec_audit_schema")
            }
            10 => {
                response["audit"]["coverage"][0]["kind"] = json!("ambiguity");
                response["audit"]["coverage"][0]["clarification"] =
                    json!("Which public interpretation applies?");
                response["audit"]["constraints"][0]["authority"] =
                    json!("unresolved_interpretation");
                (AuditStatus::Unresolved, "audit_interpretation_unresolved")
            }
            _ => (
                AuditStatus::StructurallyValidated,
                "audit_structurally_validated",
            ),
        };
        let raw = response.get("audit").cloned();
        let core: SourceResponse = serde_json::from_value(response)?;
        core.validate_core()?;
        assert_eq!(core.source, candidate.spec.as_str());
        let receipt = PublicAuditReceipt::from_response(&input, &candidate.nlfp, core, None)?;
        assert_eq!(receipt.audit_status, status);
        assert_eq!(receipt.audit_reason_code, reason);
        assert_eq!(
            receipt.audit.is_some(),
            status == AuditStatus::StructurallyValidated
        );
        assert_eq!(receipt.raw_public_audit, raw);
        assert_eq!(receipt.source, candidate.spec.as_str());
        assert_eq!(
            receipt.source_sha256,
            sha256(candidate.spec.as_str().as_bytes())?
        );
        assert_eq!(receipt.public_sha256, json_sha256(&task)?);
        assert_eq!(
            receipt.nlfp_sha256,
            sha256(candidate.nlfp.as_str().as_bytes())?
        );
        assert_eq!(receipt.context_sha256, context["audit_context_sha256"]);
        let work = audit_test_work();
        receipt.save(&work, &task, &candidate)?;
        let path = receipt_path(&work, &task, &candidate, &receipt)?;
        let original_bytes = std::fs::read(&path)?;
        let loaded =
            PublicAuditReceipt::load(&work, &task, &candidate, Some(&receipt.context_sha256))?;
        assert_eq!(
            serde_json::to_value(&loaded)?,
            serde_json::to_value(&receipt)?
        );
        receipt.save(&work, &task, &candidate)?;
        assert_eq!(std::fs::read(&path)?, original_bytes);
        assert!(PublicAuditReceipt::load(&work, &task, &candidate, Some(&"0".repeat(64))).is_err());
        // Audit uncertainty is not by itself a counterexample/repair trigger.
        assert!(
            validate_repair_feedback(&Feedback {
                alignment: unknown("independent alignment is not repair authority"),
                compilation: Evidence::Pass {
                    receipt: n("synthetic-check"),
                    evidence: n("fixture only")
                },
                computable: None,
                canonical: None,
            })
            .is_err()
        );
        std::fs::remove_dir_all(work)?;
    }
    Ok(())
}

#[test]
fn extra_outer_fields_are_lossless_untrusted_warnings_not_core_schema_or_context() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let context = protocol_context(&input, &candidate.nlfp)?;
    let extras = json!({
        "explanation":"UNTRUSTED_OUTER_SENTINEL",
        "review":[null, true, {"remark":"preserve every value"}],
        "metadata":{"context_sha256":"spoofed","source":"not the mandatory source"},
        "code":"UNTRUSTED_ALTERNATIVE_SOURCE",
        "candidate":{"source":"UNTRUSTED_OTHER_CANDIDATE"},
        "source_sha256":"spoofed", "public_sha256":"spoofed",
        "nlfp_sha256":"spoofed", "context_sha256":"spoofed",
        "audit_status":"structurally_validated",
        "untrusted_outer_auxiliary":{"status":"absent","fields":{}},
        "number":17, "null":null, "empty":[]
    });
    for audit_present in [false, true] {
        let mut response = protocol_spec_response(&context, candidate.spec.as_str());
        if !audit_present {
            response.as_object_mut().unwrap().remove("audit");
        }
        response
            .as_object_mut()
            .unwrap()
            .extend(extras.as_object().unwrap().clone());
        let source: SourceResponse = serde_json::from_value(response)?;
        source.validate_core()?;
        assert_eq!(source.source, candidate.spec.as_str());
        assert_eq!(
            serde_json::to_value(&source.untrusted_outer_fields)?,
            extras
        );
        let receipt = PublicAuditReceipt::from_response(&input, &candidate.nlfp, source, None)?;
        // This separate warning describes ALL unexpected fields, not a claim
        // that the expected typed audit or full response is semantically valid.
        assert_eq!(
            receipt.untrusted_outer_auxiliary.status,
            OuterAuxiliaryStatus::Unresolved
        );
        assert_eq!(
            receipt.untrusted_outer_auxiliary.reason_code.as_deref(),
            Some("auxiliary_outer_fields_untrusted")
        );
        assert_eq!(
            serde_json::to_value(&receipt.untrusted_outer_auxiliary.fields)?,
            extras
        );
        assert_eq!(
            receipt.audit_status,
            if audit_present {
                AuditStatus::StructurallyValidated
            } else {
                AuditStatus::Missing
            }
        );
        assert_eq!(receipt.source, candidate.spec.as_str());
        assert_eq!(
            receipt.source_sha256,
            sha256(candidate.spec.as_str().as_bytes())?
        );
        assert_eq!(receipt.public_sha256, json_sha256(&task)?);
        assert_eq!(
            receipt.nlfp_sha256,
            sha256(candidate.nlfp.as_str().as_bytes())?
        );
        assert_eq!(receipt.context_sha256, context["audit_context_sha256"]);
        let work = audit_test_work();
        receipt.save(&work, &task, &candidate)?;
        let path = receipt_path(&work, &task, &candidate, &receipt)?;
        let bytes = std::fs::read(&path)?;
        let loaded =
            PublicAuditReceipt::load(&work, &task, &candidate, Some(&receipt.context_sha256))?;
        assert_eq!(
            serde_json::to_value(&loaded)?,
            serde_json::to_value(&receipt)?
        );
        receipt.save(&work, &task, &candidate)?;
        assert_eq!(std::fs::read(&path)?, bytes);
        let prior = prior_audit_evidence(Some(&loaded))?;
        assert_eq!(
            prior["prior_untrusted_outer_auxiliary_status"],
            "unresolved"
        );
        assert!(!prior.to_string().contains("UNTRUSTED_OUTER_SENTINEL"));
        assert!(!prior.to_string().contains("UNTRUSTED_ALTERNATIVE_SOURCE"));
        assert_eq!(prior["prior_public_audit_sha256"], json_sha256(&receipt)?);
        persist_compiler_readiness(
            &work,
            &receipt,
            &Check {
                ok: true,
                definitive_rejection: false,
                artifact: "synthetic-exact-core-check".into(),
                diagnostic: "synthetic; no Lean".into(),
                native: false,
            },
        )?;
        let directory = work
            .join("public-semantic-audit")
            .join(&receipt.source_sha256);
        let trace_path = std::fs::read_dir(directory)?
            .filter_map(|e| e.ok())
            .find(|e| e.file_name().to_string_lossy().starts_with("compiler-"))
            .unwrap()
            .path();
        let trace: Value = serde_json::from_slice(&std::fs::read(trace_path)?)?;
        assert_eq!(trace["readiness"], "accepted");
        assert_eq!(trace["untrusted_outer_auxiliary_status"], "unresolved");
        // A machine status cannot be forged by naming a model field after it,
        // nor may corrupt on-disk status be silently repaired on reload.
        let mut tampered = serde_json::to_value(&receipt)?;
        tampered["untrusted_outer_auxiliary"]["status"] = json!("absent");
        crate::runtime::circuit::atomic_json(&path, &tampered)?;
        assert!(
            PublicAuditReceipt::load(&work, &task, &candidate, Some(&receipt.context_sha256))
                .is_err()
        );
        std::fs::remove_dir_all(work)?;
    }
    Ok(())
}

#[test]
fn mandatory_source_is_never_searched_in_auxiliary_code_candidate_or_metadata() -> Result<()> {
    let (_, _, candidate) = provenance_fixture()?;
    let source = candidate.spec.as_str();
    for response in [
        json!({"code":source}),
        json!({"candidate":source}),
        json!({"candidate":{"source":source}}),
        json!({"metadata":{"source":source}}),
        json!({"source":null,"code":source,"candidate":{"source":source}}),
        json!({"source":17,"code":source}),
        json!({"source":[],"candidate":source}),
        json!([{"source":source}]),
        json!(source),
        Value::Null,
    ] {
        assert!(serde_json::from_value::<SourceResponse>(response).is_err());
    }
    for primary in [
        "def problem_spec : Prop := by sorry",
        "def unrelated : Prop := True",
    ] {
        let response: SourceResponse = serde_json::from_value(
            json!({"source":primary,"code":source,"candidate":{"source":source}}),
        )?;
        assert!(response.validate_core().is_err());
        assert_eq!(response.source, primary);
    }
    Ok(())
}

#[test]
fn unknown_parent_repair_keeps_actual_history_without_inventing_a_verified_ledger() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let work = audit_test_work();
    let parent = PublicAuditReceipt::from_response(
        &input,
        &candidate.nlfp,
        SourceResponse {
            source: candidate.spec.as_str().into(),
            audit: None,
            ..Default::default()
        },
        None,
    )?;
    parent.save(&work, &task, &candidate)?;
    let prior = prior_audit_evidence(Some(&parent))?;
    assert_eq!(prior["prior_audit_status"], "missing");
    assert_eq!(prior["previous_source_sha256"], parent.source_sha256);
    assert!(prior["previous_public_audit"].is_null());
    assert_eq!(prior["prior_public_audit_sha256"], json_sha256(&parent)?);
    let repaired = Candidate {
        nlfp: candidate.nlfp.clone(),
        spec: n(candidate.spec.as_str().replace("xs", "items")),
    };
    let mut context = protocol_context(&input, &candidate.nlfp)?;
    context
        .as_object_mut()
        .unwrap()
        .extend(prior.as_object().unwrap().clone());
    for mutation in 0..3 {
        let mut response = protocol_spec_response(&context, repaired.spec.as_str());
        let reason = match mutation {
            1 => {
                response["audit"]["previous_source_sha256"] = Value::Null;
                "spec_predecessor_binding"
            }
            2 => {
                response["audit"]["context_sha256"] = json!("stale");
                "spec_context_binding"
            }
            _ => "audit_parent_unresolved",
        };
        let receipt = PublicAuditReceipt::from_response(
            &input,
            &candidate.nlfp,
            serde_json::from_value(response)?,
            Some(&parent),
        )?;
        assert_eq!(receipt.audit_status, AuditStatus::Unresolved);
        assert_eq!(receipt.audit_reason_code, reason);
        assert!(receipt.audit.is_none());
        assert_eq!(
            receipt.previous_source_sha256.as_deref(),
            Some(parent.source_sha256.as_str())
        );
        assert_eq!(receipt.source, repaired.spec.as_str());
        receipt.save(&work, &task, &repaired)?;
        let request = prior_audit_evidence(Some(&receipt))?;
        assert!(request["previous_public_audit"].is_null());
        assert!(
            request.get("prior_unresolved_public_audit").is_none(),
            "raw rejected self-report is not recovery guidance"
        );
        // Read the exact retained receipt as well as the deterministic selected one.
        let exact = PublicAuditReceipt::read(&receipt_path(&work, &task, &repaired, &receipt)?)?;
        assert_eq!(exact.audit_reason_code, reason);
        PublicAuditReceipt::load(&work, &task, &repaired, Some(&parent.context_sha256))?;
    }
    let noop = PublicAuditReceipt::from_response(
        &input,
        &candidate.nlfp,
        SourceResponse {
            source: candidate.spec.as_str().into(),
            audit: None,
            ..Default::default()
        },
        Some(&parent),
    )?;
    noop.save(&work, &task, &candidate)?;
    persist_repair_attempt(&work, &parent, &noop)?;
    assert_eq!(noop.source_sha256, parent.source_sha256);
    assert_eq!(noop.audit_status, AuditStatus::Missing);
    PublicAuditReceipt::load(&work, &task, &candidate, None)?;
    // Genuine missing machine provenance is never patched up from the model.
    std::fs::remove_file(receipt_path(&work, &task, &candidate, &parent)?)?;
    assert!(PublicAuditReceipt::load(&work, &task, &candidate, None).is_err());
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn machine_provenance_rejects_fabricated_valid_status_and_foreign_parent_context() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let mut receipt = PublicAuditReceipt::from_response(
        &input,
        &candidate.nlfp,
        SourceResponse {
            source: candidate.spec.as_str().into(),
            audit: None,
            ..Default::default()
        },
        None,
    )?;
    let work = audit_test_work();
    receipt.audit_status = AuditStatus::StructurallyValidated;
    receipt.audit_reason_code = "audit_structurally_validated".into();
    receipt.audit = Some(protocol_audit(&input, &candidate)?);
    receipt.save(&work, &task, &candidate)?;
    assert!(
        PublicAuditReceipt::load(&work, &task, &candidate, None).is_err(),
        "missing raw self-review must not acquire a fake validated ledger"
    );
    // A raw audit's own hash claims cannot override the machine request binding.
    receipt.context_sha256 = "0".repeat(64);
    assert!(
        PublicAuditReceipt::from_response(
            &input,
            &candidate.nlfp,
            SourceResponse {
                source: candidate.spec.as_str().into(),
                audit: None,
                ..Default::default()
            },
            Some(&receipt)
        )
        .is_err()
    );
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn partial_audit_compiler_trace_passes_core_and_never_upgrades_auxiliary_evidence() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let work = audit_test_work();
    let missing = PublicAuditReceipt::from_response(
        &input,
        &candidate.nlfp,
        SourceResponse {
            source: candidate.spec.as_str().into(),
            audit: None,
            ..Default::default()
        },
        None,
    )?;
    let unresolved = PublicAuditReceipt::from_response(
        &input,
        &candidate.nlfp,
        SourceResponse {
            source: candidate.spec.as_str().into(),
            audit: Some(json!({"unverified":"PUBLIC_AUX_ONLY_SENTINEL"})),
            ..Default::default()
        },
        None,
    )?;
    for receipt in [&missing, &unresolved] {
        receipt.save(&work, &task, &candidate)?;
        let check = || Check {
            ok: true,
            definitive_rejection: false,
            artifact: "synthetic-exact-check.json".into(),
            diagnostic: "synthetic, no Lean invoked".into(),
            native: false,
        };
        persist_compiler_readiness(&work, receipt, &check())?;
        persist_compiler_readiness(&work, receipt, &check())?;
        assert!(matches!(
            compilation_evidence(check()),
            Evidence::Pass { .. }
        ));
        let public = prior_audit_evidence(Some(receipt))?;
        assert!(!public.to_string().contains("PUBLIC_AUX_ONLY_SENTINEL"));
        assert!(public["previous_public_audit"].is_null());
    }
    let directory = work
        .join("public-semantic-audit")
        .join(&missing.source_sha256);
    let traces = std::fs::read_dir(directory)?
        .filter_map(|e| e.ok())
        .filter(|e| e.file_name().to_string_lossy().starts_with("compiler-"))
        .collect::<Vec<_>>();
    assert_eq!(
        traces.len(),
        2,
        "same source/check, distinct auxiliary provenance is immutable"
    );
    for path in traces {
        let trace: Value = serde_json::from_slice(&std::fs::read(path.path())?)?;
        assert_eq!(trace["readiness"], "accepted");
        assert_eq!(trace["source_sha256"], missing.source_sha256);
        assert!(matches!(
            trace["audit_status"].as_str(),
            Some("missing" | "unresolved")
        ));
    }
    assert_eq!(
        PublicAuditReceipt::load(&work, &task, &candidate, None)?.source,
        candidate.spec.as_str()
    );
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn public_noop_repair_attempts_and_exact_compiler_receipts_are_separate_evidence() -> Result<()> {
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = || GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let work = audit_test_work();
    let original = save_protocol_candidate(&work, input(), &candidate)?;
    let mut audit = original.audit.clone().unwrap();
    audit.previous_source_sha256 = Some(original.source_sha256.clone());
    let noop = PublicAuditReceipt::new(
        &input(),
        &candidate.nlfp,
        candidate.spec.as_str(),
        audit,
        Some(&original),
    )?;
    noop.save(&work, &task, &candidate)?;
    noop.save(&work, &task, &candidate)?;
    for _ in 0..2 {
        persist_repair_attempt(&work, &original, &noop)?;
    }
    PublicAuditReceipt::load(&work, &task, &candidate, Some(&original.context_sha256))?;
    let directory = work
        .join("public-semantic-audit")
        .join(&original.source_sha256);
    let attempts = std::fs::read_dir(&directory)?
        .filter_map(|e| e.ok())
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with("repair-attempt-")
        })
        .collect::<Vec<_>>();
    assert_eq!(attempts.len(), 2);
    for attempt in attempts {
        let data: Value = serde_json::from_slice(&std::fs::read(attempt.path())?)?;
        assert_eq!(data["source_changed"], false);
        assert_eq!(data["status"], "source_unchanged");
        assert_eq!(data["previous_source_sha256"], data["source_sha256"]);
        assert_eq!(data["previous_audit_sha256"], json_sha256(&original)?);
        assert_eq!(data["audit_sha256"], json_sha256(&noop)?);
    }
    for (i, (ok, rejected)) in [(false, true), (false, false), (true, false)]
        .into_iter()
        .enumerate()
    {
        persist_compiler_readiness(
            &work,
            &noop,
            &Check {
                ok,
                definitive_rejection: rejected,
                artifact: format!("exact-check-{i}.json"),
                diagnostic: "compiler-only diagnostic".into(),
                native: false,
            },
        )?;
    }
    let mut compiler = std::fs::read_dir(&directory)?
        .filter_map(|e| e.ok())
        .filter(|e| e.file_name().to_string_lossy().starts_with("compiler-"))
        .map(|e| serde_json::from_slice::<Value>(&std::fs::read(e.path()).unwrap()).unwrap())
        .collect::<Vec<_>>();
    compiler.sort_by_key(|v| v["exact_check_receipt"].as_str().unwrap().to_owned());
    assert_eq!(compiler.len(), 3);
    for (i, status) in ["rejected", "unresolved", "accepted"]
        .into_iter()
        .enumerate()
    {
        assert_eq!(compiler[i]["source_sha256"], original.source_sha256);
        assert_eq!(compiler[i]["readiness"], status);
        assert_eq!(
            compiler[i]["exact_check_receipt"],
            format!("exact-check-{i}.json")
        );
    }
    assert_eq!(
        std::fs::read_dir(PublicAuditReceipt::directory(&work, &task, &candidate)?)?.count(),
        2
    );
    std::fs::remove_dir_all(work)?;
    Ok(())
}

#[test]
fn public_audit_bound_does_not_truncate_full_source_or_ban_logical_forms() -> Result<()> {
    let (task, prompts, mut candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let mut audit = protocol_audit(&input, &candidate)?;
    let body = "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := ∃ ys, ys = xs ∧ f xs = ys";
    for row in &mut audit.coverage {
        row.source_excerpt = "ys = xs ∧ f xs = ys".into();
    }
    audit.constraints[0].source_excerpt = "ys = xs ∧ f xs = ys".into();
    candidate.spec = n(format!("{}{body}", "\n".repeat(MAX_AUDIT_BYTES + 1)));
    validate_spec_source(candidate.spec.as_str())?;
    validate_audit(
        candidate.spec.as_str(),
        &audit,
        &public_clauses(task.natural_language()),
        &json_sha256(&(&input, &candidate.nlfp))?,
        None,
    )?;
    let decoded: Spec = serde_json::from_value(json!({"source":candidate.spec,"audit":audit}))?;
    assert_eq!(decoded.source, candidate.spec.as_str());
    assert!(decoded.source.len() > MAX_AUDIT_BYTES);
    Ok(())
}

#[test]
fn public_lean_string_api_context_is_pinned_available_and_small() -> Result<()> {
    let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let context = pinned_string_context(&repository)?;
    assert_eq!(context["unavailable"], json!([]));
    let excerpts = context["verified_public_excerpts"].as_array().unwrap();
    assert_eq!(excerpts.len(), 3);
    let pin = std::fs::read_to_string(repository.join("lean-toolchain"))?;
    for excerpt in excerpts {
        assert_eq!(excerpt["toolchain"], pin.trim());
    }
    let text = context.to_string();
    assert!(
        text.contains("structure String where")
            && text.contains("mk ::")
            && text.contains("data : List Char")
    );
    assert!(text.contains("def toList (s : String) : List Char :=") && text.contains("s.data"));
    assert!(text.contains("def «prefix»") && text.contains("leading_parser"));
    assert!(text.len() < 4096);
    assert_eq!(
        sha256(b"abc")?,
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    Ok(())
}

#[test]
fn source_schema_requires_declaration_and_rejects_unsafe_code() -> Result<()> {
    for source in [
        "",
        "def other : Prop := True",
        "def problem_spec : Prop := by sorry",
        "import Lake\ndef problem_spec : Prop := True",
    ] {
        assert!(validate_spec_source(source).is_err());
    }
    validate_spec_source(
        "def problem_spec (implementation : Nat → Nat) (x : Nat) : Prop := ∀ y, y > x → implementation y > x",
    )?;
    assert!(
        serde_json::from_value::<Spec>(
            json!({"source":"def problem_spec : Prop := True", "reference":"hidden"})
        )
        .is_err()
    );
    Ok(())
}
#[test]
fn selection_enforces_unknown_ids_duplicates_and_configured_limit() -> Result<()> {
    let skills = vec![Skill {
        id: n("known"),
        content: n("public guidance"),
    }];
    validate_selection(&[], &skills, 1)?;
    validate_selection(&["known".into()], &skills, 1)?;
    for (ids, limit) in [
        (vec!["unknown".into()], 1),
        (vec!["known".into(), "known".into()], 5),
        (vec!["known".into()], 0),
    ] {
        assert!(validate_selection(&ids, &skills, limit).is_err());
    }
    let diagnostic = validate_selection(&["unknown".into()], &skills, 1)
        .unwrap_err()
        .to_string();
    assert!(diagnostic.contains("unknown") && diagnostic.contains("supplied skill IDs"));
    Ok(())
}
#[test]
fn semantic_schema_rejects_empty_text_labels_and_invalid_points() -> Result<()> {
    assert!(Text { text: " \n".into() }.validate().is_err());
    assert!(
        Alignment {
            equivalent: Judgment::Known(true),
            explanation: "".into()
        }
        .validate()
        .is_err()
    );
    assert!(
        serde_json::from_value::<Alignment>(json!({"equivalent":"true","explanation":"x"}))
            .is_err()
    );
    let points: Points =
        serde_json::from_value(json!({"positive":[{"arguments":[0],"output":1}], "negative":[]}))?;
    assert!(points.validate_counts(1, 1).is_err());
    let points: Points = serde_json::from_value(
        json!({"positive":[{"arguments":[{"invalid":1}],"output":1}], "negative":[]}),
    )?;
    let task_type = crate::interop::TypeDesc::from_value_types(
        vec![crate::interop::ValueType::Int],
        crate::interop::ValueType::Int,
    )?;
    assert!(points.validate_typed(&task_type).is_err());
    Ok(())
}
#[test]
fn aggregate_checks_budgets_before_controller_persistence() -> Result<()> {
    let prompts = Prompts {
        encoder: n("encoder"),
        generator: n("generator"),
        decoder: n("decoder"),
    };
    let bundle = Bundle {
        fold: 0,
        round: 1,
        training_ids: vec!["training-only".into()],
        prompts: prompts.clone(),
        skills: vec![],
    };
    let skill = Skill {
        id: n("new"),
        content: n("general lesson"),
    };
    let mut aggregate = Aggregate {
        prompts,
        skill_updates: vec![skill.clone()],
    };
    validate_aggregate(&aggregate, &bundle, &Budgets::default())?;
    let tiny = Budgets {
        skill_chars: 2,
        ..Default::default()
    };
    assert!(validate_aggregate(&aggregate, &bundle, &tiny).is_err());
    let zero = Budgets {
        new_skills: 0,
        ..Default::default()
    };
    assert!(validate_aggregate(&aggregate, &bundle, &zero).is_err());
    aggregate.skill_updates.push(skill);
    assert!(validate_aggregate(&aggregate, &bundle, &Budgets::default()).is_err());
    Ok(())
}
#[test]
fn unknown_and_independent_alignment_cannot_request_repair() -> Result<()> {
    for compilation in [
        Evidence::Unknown {
            reason: n("timeout"),
        },
        Evidence::InfrastructureError {
            reason: n("worker failed"),
        },
        Evidence::NotAttempted {
            reason: n("unavailable"),
        },
    ] {
        let mut feedback = Feedback {
            alignment: Evidence::Fail {
                receipt: n("isolated judge"),
                evidence: n("not public feedback"),
            },
            compilation,
            computable: Some(Evidence::Unknown {
                reason: n("search unresolved"),
            }),
            canonical: None,
        };
        assert!(validate_repair_feedback(&feedback).is_err());
        feedback.compilation = Evidence::Fail {
            receipt: n("source-bound compiler"),
            evidence: n("type error"),
        };
        validate_repair_feedback(&feedback)?;
    }
    Ok(())
}
#[test]
fn representation_review_catches_index_coefficient_and_base_case_risks_without_claiming_proof() {
    let review = representation_review(
        "Differentiate a polynomial from coefficient list xs.",
        "The derivative drops the constant and shifts coefficients.",
        "def derivative xs := derivativeTail xs 1",
    );
    assert_eq!(review.status, RepresentationReviewStatus::ReviewRequired);
    assert!(
        review
            .triggers
            .iter()
            .any(|item| item == "coefficient positions")
    );
    assert!(
        review
            .triggers
            .iter()
            .any(|item| item == "index shift and base case")
    );
    assert_eq!(
        review.boundary_cases,
        [
            "constant/singleton input",
            "one-step input",
            "two-step input"
        ]
    );
    assert!(
        review
            .limitation
            .contains("do not prove semantic equivalence")
    );

    let ordinary =
        representation_review("Keep every item in order.", "Return the list.", "f xs = xs");
    assert_eq!(ordinary.status, RepresentationReviewStatus::NotTriggered);
}

#[test]
fn representation_review_boundary_matrix_covers_empty_singleton_ties_and_guards() {
    for (public, nlfp, expected) in [
        (
            "Recursively return a prefix.",
            "Base case is empty.",
            "empty input",
        ),
        (
            "Find a maximum; ties are allowed.",
            "Any minimum witness is valid.",
            "extremal witness and tie boundary",
        ),
        (
            "If the list is nonempty, preserve it.",
            "Use the explicit guard.",
            "nearest boundary",
        ),
    ] {
        let review = representation_review(public, nlfp, "def problem_spec := True");
        assert_eq!(review.status, RepresentationReviewStatus::ReviewRequired);
        assert!(
            review.boundary_cases.iter().any(|item| item == expected)
                || review.triggers.iter().any(|item| item == expected)
        );
    }
}

#[test]
fn learned_guidance_dedup_is_case_and_punctuation_insensitive_but_keeps_words() {
    assert_eq!(
        guidance_key("Check index shifts, base-cases!"),
        "check index shifts base cases"
    );
    assert_eq!(
        guidance_key("check INDEX shifts: base cases"),
        "check index shifts base cases"
    );
    assert_ne!(
        guidance_key("preserve guards"),
        guidance_key("preserve ties")
    );
    let skills = vec![
        Skill {
            id: n("a"),
            content: n("Check index shifts, base-cases!"),
        },
        Skill {
            id: n("b"),
            content: n("check INDEX shifts: base cases"),
        },
    ];
    let aggregate = Aggregate {
        prompts: Prompts {
            encoder: n("e"),
            generator: n("g"),
            decoder: n("d"),
        },
        skill_updates: skills,
    };
    let bundle = Bundle {
        fold: 0,
        round: 0,
        training_ids: vec![],
        prompts: aggregate.prompts.clone(),
        skills: vec![],
    };
    assert!(validate_aggregate(&aggregate, &bundle, &Budgets::default()).is_err());
}

#[test]
fn public_support_inventory_is_public_and_contextual_without_private_fallback() -> Result<()> {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let inventory = public_support_inventory(&repo, &["import CleverImports".into()])?;
    assert_eq!(inventory["source"], "reviewed public support only");
    assert!(inventory["declarations"].as_array().is_some());
    assert!(!inventory.to_string().contains("problem_spec"));
    assert_eq!(inventory["unresolved_imports"], json!([]));
    Ok(())
}

mod label_controller_consumption {
    use super::*;
    use std::{
        collections::BTreeMap,
        sync::{
            Mutex,
            atomic::{AtomicUsize, Ordering},
        },
    };

    fn pass() -> Evidence {
        Evidence::Pass {
            receipt: n("offline-fixture"),
            evidence: n("synthetic check only"),
        }
    }
    fn fail() -> Evidence {
        Evidence::Fail {
            receipt: n("offline-authority"),
            evidence: n("synthetic definitive rejection"),
        }
    }
    #[derive(Default)]
    struct Memory(Mutex<BTreeMap<String, StoredArtifact>>);
    impl Store for Memory {
        async fn load(&self, name: &str) -> Result<Option<StoredArtifact>> {
            Ok(self.0.lock().unwrap().get(name).cloned())
        }
        async fn commit(&self, name: &str, artifact: &StoredArtifact) -> Result<()> {
            // Exercise the same tagged serialization consumed on resume.
            let persisted = serde_json::from_value(serde_json::to_value(artifact)?)?;
            self.0.lock().unwrap().insert(name.into(), persisted);
            Ok(())
        }
    }
    // Controller-only evidence fixture, not the native generation/JSON adapter.
    // Native protocol fixtures above and below require the typed audit.
    struct Model {
        compilation: Evidence,
        public: Evidence,
        repairs: AtomicUsize,
        public_checks: AtomicUsize,
    }
    impl Backend for Model {
        fn identity(&self) -> &str {
            "offline-label-controller"
        }
        async fn reconstruct(&self, _: Scope<'_>, _: ReconstructionInput<'_>) -> Result<NonEmpty> {
            Ok(n("synthetic training reconstruction"))
        }
        async fn encode(&self, _: Scope<'_>, input: GenerationInput<'_>) -> Result<NonEmpty> {
            assert!(!serde_json::to_string(&input)?.contains("ISOLATED-"));
            Ok(n("synthetic public interpretation"))
        }
        async fn decode(
            &self,
            _: Scope<'_>,
            _: &PublicTask,
            _: &Prompts,
            _: &NonEmpty,
        ) -> Result<NonEmpty> {
            Ok(n("initial"))
        }
        async fn training_tests(
            &self,
            _: Scope<'_>,
            _: &PublicTask,
            _: &Candidate,
        ) -> Result<Vec<TestCase>> {
            Ok(vec![])
        }
        async fn alignment(&self, _: Scope<'_>, _: &AlignmentInput<'_>) -> Result<Evidence> {
            Ok(pass())
        }
        async fn compile(
            &self,
            _: Scope<'_>,
            _: &PublicTask,
            candidate: &Candidate,
        ) -> Result<Evidence> {
            Ok(if candidate.spec.as_str() == "after-repair" {
                pass()
            } else {
                self.compilation.clone()
            })
        }
        async fn computable_feedback(
            &self,
            _: Scope<'_>,
            _: &ComputableInput<'_>,
        ) -> Result<Evidence> {
            Ok(pass())
        }
        async fn aggregate(
            &self,
            _: Scope<'_>,
            _: Phase,
            bundle: &Bundle,
            _: &[TrainingRecord],
        ) -> Result<Aggregate> {
            Ok(Aggregate {
                prompts: bundle.prompts.clone(),
                skill_updates: vec![],
            })
        }
        async fn direct(&self, _: Scope<'_>, _: DirectInput<'_>) -> Result<NonEmpty> {
            Ok(n("initial"))
        }
        async fn public_test_feedback(
            &self,
            _: Scope<'_>,
            _: &PublicTask,
            candidate: &Candidate,
            _: &[TestCase],
        ) -> Result<Evidence> {
            self.public_checks.fetch_add(1, Ordering::SeqCst);
            Ok(if candidate.spec.as_str() == "after-repair" {
                pass()
            } else {
                self.public.clone()
            })
        }
        async fn repair(
            &self,
            _: Scope<'_>,
            input: GenerationInput<'_>,
            candidate: &Candidate,
            feedback: &Feedback,
        ) -> Result<Candidate> {
            validate_repair_feedback(feedback)?;
            assert!(matches!(feedback.alignment, Evidence::NotAttempted { .. }));
            assert!(feedback.canonical.is_none());
            assert!(!serde_json::to_string(&(input, feedback))?.contains("ISOLATED-"));
            self.repairs.fetch_add(1, Ordering::SeqCst);
            Ok(Candidate {
                nlfp: candidate.nlfp.clone(),
                spec: n("after-repair"),
            })
        }
    }
    struct Judge;
    impl Evaluator for Judge {
        fn identity(&self) -> &str {
            "offline-isolated-label-judge"
        }
        async fn prepare_fixed(
            &self,
            _: &Config,
            _: &PublicTask,
            _: &Reference,
            _: usize,
            _: Option<&str>,
        ) -> Result<FixedInputs> {
            anyhow::bail!("synthetic fixed coverage unavailable")
        }
        async fn evaluate(
            &self,
            _: Scope<'_>,
            _: Channel,
            _: EvaluationInput<'_>,
        ) -> Result<Evidence> {
            Ok(Evidence::Fail {
                receipt: n("ISOLATED-judge"),
                evidence: n("ISOLATED-evaluation-never-repair"),
            })
        }
    }

    #[tokio::test]
    async fn controller_persists_unknown_without_repair_and_preserves_other_branches() -> Result<()>
    {
        let FeedbackCase::Unresolved(public_conflict) = label_disagreement_fixture(false, false)
        else {
            unreachable!()
        };
        let public_unknown = feedback_result(vec![], vec![public_conflict], vec![])?;
        let infrastructure = Evidence::InfrastructureError {
            reason: n("synthetic unavailable worker"),
        };
        let not_attempted = Evidence::NotAttempted {
            reason: n("synthetic skipped"),
        };
        // Neither UNKNOWN nor other non-fail public outcomes may repair. A
        // definitive Fail still does; compilation Fail has its own repair path.
        for (compilation, public, condition, compile_budget, test_budget, repairs, public_checks) in [
            (pass(), public_unknown.clone(), Condition::Full, 2, 1, 0, 1),
            (pass(), pass(), Condition::Full, 2, 1, 0, 1),
            (pass(), infrastructure.clone(), Condition::Full, 2, 1, 0, 1),
            (pass(), not_attempted.clone(), Condition::Full, 2, 1, 0, 1),
            (pass(), fail(), Condition::Full, 2, 1, 1, 2),
            (fail(), public_unknown.clone(), Condition::Full, 2, 1, 1, 1),
            (
                unknown("compiler timeout"),
                fail(),
                Condition::Full,
                2,
                1,
                0,
                0,
            ),
            (infrastructure, fail(), Condition::Full, 2, 1, 0, 0),
            (not_attempted, fail(), Condition::Full, 2, 1, 0, 0),
            (fail(), public_unknown.clone(), Condition::Full, 0, 1, 0, 0),
            (pass(), public_unknown.clone(), Condition::Full, 2, 0, 0, 0),
            (
                pass(),
                public_unknown.clone(),
                Condition::NoComputableFeedback,
                2,
                1,
                0,
                0,
            ),
            (pass(), public_unknown, Condition::Direct, 2, 1, 0, 0),
        ] {
            let config: Config = serde_json::from_value(json!({
                "schema":SCHEMA,"dataset":"offline","source_revision":"offline",
                "model":"offline-fixture","prover_model":"offline-fixture",
                "adapter_revision":"offline-label-controller","condition":condition,
                "paper_protocol":false,"folds":2,"rounds":1,"only_folds":[0],
                "shuffle_seed":0,"few_shot_count":1,"fixed_positive":1,"fixed_negative":1,
                "training_positive":1,"training_negative":1,"allow_partial_fixed":true,
                "budgets":Budgets { compile_repairs: compile_budget, testcase_repairs: test_budget, ..Default::default() }
            }))?;
            let tasks = (0..4)
                .map(|i| {
                    Ok(Task {
                        public: PublicTask::new(
                            format!("fixture-{i}"),
                            "synthetic public wording",
                            "def implementation (x : Nat) : Nat",
                            vec![],
                        )?,
                        reference: Reference::new(n("offline"), n("ISOLATED-reference"), None),
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let controller = Controller::new(
                config,
                tasks,
                Prompts {
                    encoder: n("seed"),
                    generator: n("seed"),
                    decoder: n("seed"),
                },
            )?;
            let expected_compile_error =
                !matches!(compilation, Evidence::Pass { .. }) && repairs == 0;
            let model = Model {
                compilation,
                public: public.clone(),
                repairs: AtomicUsize::new(0),
                public_checks: AtomicUsize::new(0),
            };
            let memory = Memory::default();
            let steps = [Step::Train, Step::Forward, Step::Evaluate, Step::Metrics];
            let result = controller
                .run(&model, &Judge, &memory, &steps, false)
                .await?;
            assert_eq!(result.endpoints.len(), 2);
            assert_eq!(model.repairs.load(Ordering::SeqCst), repairs * 2);
            assert_eq!(
                model.public_checks.load(Ordering::SeqCst),
                public_checks * 2
            );
            for endpoint in &result.endpoints {
                assert_eq!(
                    endpoint.error.is_some(),
                    expected_compile_error,
                    "compiler non-readiness remains explicit with unchanged denominator/evidence"
                );
                assert_eq!(
                    endpoint.spec.as_ref().unwrap().as_str(),
                    if repairs > 0 {
                        "after-repair"
                    } else {
                        "initial"
                    }
                );
                assert!(!serde_json::to_string(&endpoint.repair_feedback)?.contains("ISOLATED-"));
                if public_checks > 0 && repairs == 0 {
                    assert_eq!(
                        endpoint.repair_feedback.last().unwrap().computable.as_ref(),
                        Some(&public)
                    );
                }
            }
            let resumed = controller
                .run(
                    &model,
                    &Judge,
                    &memory,
                    &[Step::Forward, Step::Evaluate, Step::Metrics],
                    true,
                )
                .await?;
            assert_eq!(resumed.endpoints, result.endpoints);
            assert_eq!(model.repairs.load(Ordering::SeqCst), repairs * 2);
            assert_eq!(
                model.public_checks.load(Ordering::SeqCst),
                public_checks * 2
            );
        }
        Ok(())
    }
}

#[test]
fn compile_feedback_preserves_complete_diagnostic_and_unknown_status() {
    let diagnostic = "file.lean:7: error: unknown constant Fixture.missing\ncontext with ∀ x and guard\nlast diagnostic line\n";
    for definitive_rejection in [false, true] {
        let evidence = compilation_evidence(Check {
            ok: false,
            definitive_rejection,
            artifact: "bound-source.result.json".into(),
            diagnostic: diagnostic.into(),
            native: false,
        });
        let serialized = serde_json::to_value(&evidence).unwrap();
        let text = serialized[if definitive_rejection {
            "evidence"
        } else {
            "reason"
        }]
        .as_str()
        .unwrap();
        assert!(text.contains(diagnostic));
        assert!(
            text.contains("bound-source.result.json")
                || serialized["receipt"] == "bound-source.result.json"
        );
        if definitive_rejection {
            assert!(matches!(evidence, Evidence::Fail { .. }));
            assert!(text.contains("not a semantic counterexample"));
        } else {
            assert!(matches!(evidence, Evidence::Unknown { .. }));
        }
    }
}

const CORE_LOOPBACK_AUX: [&str; 8] = [
    "aux_missing",
    "aux_null",
    "aux_partial",
    "aux_excerpt",
    "aux_authority",
    "aux_valid",
    "aux_outer_explanation_missing_audit",
    "aux_outer_candidates",
];
const CORE_LOOPBACK_BAD: [&str; 7] = [
    "core_missing",
    "core_wrong_type",
    "core_missing_with_alternatives",
    "core_nonobject",
    "core_malformed_json",
    "core_unsafe",
    "core_no_declaration",
];

/// Pure transport/admission regression: no Runtime construction, Lean, pool,
/// external endpoint, inherited credentials, repository .env, or model calls.
#[tokio::test]
async fn core_auxiliary_loopback_admission_and_four_attempt_core_bound() -> Result<()> {
    const CHILD: &str = "NLSPEC_BRIDGE_CORE_LOOPBACK_CHILD";
    if std::env::var_os(CHILD).is_some() {
        return match core_auxiliary_loopback_child().await {
            Ok(()) => Ok(()),
            Err(error) => {
                eprintln!("core loopback child error: {error:#}");
                Err(error)
            }
        };
    }
    use tokio::{
        io::{AsyncReadExt, AsyncWriteExt},
        net::TcpListener,
    };
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let endpoint = format!("http://{}/v1", listener.local_addr()?);
    let requests = Arc::new(std::sync::Mutex::new(Vec::<Value>::new()));
    let observed = requests.clone();
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    let good = protocol_spec_response(
        &protocol_context(&input, &candidate.nlfp)?,
        candidate.spec.as_str(),
    );
    let worker = tokio::spawn(async move {
        while let Ok((mut socket, _)) = listener.accept().await {
            let mut bytes = Vec::new();
            let mut buffer = [0; 8192];
            let (header_end, length) = loop {
                let size = socket.read(&mut buffer).await.unwrap();
                assert!(size > 0);
                bytes.extend_from_slice(&buffer[..size]);
                if let Some(at) = bytes.windows(4).position(|s| s == b"\r\n\r\n") {
                    let header = String::from_utf8_lossy(&bytes[..at]);
                    let length: usize = header
                        .lines()
                        .find_map(|line| {
                            line.to_ascii_lowercase()
                                .strip_prefix("content-length:")
                                .map(|s| s.trim().parse().unwrap())
                        })
                        .unwrap();
                    break (at + 4, length);
                }
            };
            while bytes.len() < header_end + length {
                let size = socket.read(&mut buffer).await.unwrap();
                assert!(size > 0);
                bytes.extend_from_slice(&buffer[..size]);
            }
            let request: Value =
                serde_json::from_slice(&bytes[header_end..header_end + length]).unwrap();
            let user: Value =
                serde_json::from_str(request["messages"][1]["content"].as_str().unwrap()).unwrap();
            let case = user["case"].as_str().unwrap();
            let mut response = good.clone();
            match case {
                "aux_missing" => {
                    response.as_object_mut().unwrap().remove("audit");
                }
                "aux_null" => response["audit"] = Value::Null,
                "aux_partial" => {
                    response["audit"] = json!({"partial":"RAW_REJECTED_RESPONSE_SENTINEL"})
                }
                "aux_excerpt" => {
                    response["audit"]["coverage"][0]["source_excerpt"] =
                        json!("RAW_REJECTED_RESPONSE_SENTINEL")
                }
                "aux_authority" => {
                    response["audit"]["constraints"][0]["kind"] = json!("input");
                    response["audit"]["constraints"][0]["placement"] = json!("guard");
                    response["audit"]["constraints"][0]["clause_ids"] = json!(["public-signature"]);
                }
                "aux_valid" => {}
                "aux_outer_explanation_missing_audit" => {
                    response.as_object_mut().unwrap().remove("audit");
                    response["explanation"] = json!("RAW_REJECTED_RESPONSE_SENTINEL");
                    response["review"] = json!({"notes":[null, true, 17]});
                }
                "aux_outer_candidates" => {
                    response["code"] = json!("RAW_REJECTED_RESPONSE_SENTINEL");
                    response["candidate"] = json!({"source":"NEVER_USE_THIS_ALTERNATIVE"});
                    response["metadata"] = json!({"context_sha256":"spoofed"});
                }
                "core_missing" => {
                    response.as_object_mut().unwrap().remove("source");
                }
                "core_wrong_type" => {
                    response["code"] = response["source"].clone();
                    response["source"] = json!(17);
                }
                "core_missing_with_alternatives" => {
                    response["code"] = response["source"].clone();
                    response["candidate"] = json!({"source":response["source"]});
                    response.as_object_mut().unwrap().remove("source");
                }
                "core_nonobject" => response = json!([good.clone()]),
                "core_malformed_json" => {}
                "core_unsafe" => {
                    response["source"] = json!(
                        "def problem_spec : Prop := by sorry\n-- RAW_REJECTED_RESPONSE_SENTINEL"
                    )
                }
                "core_no_declaration" => {
                    response["source"] =
                        json!("def unrelated : Prop := True\n-- RAW_REJECTED_RESPONSE_SENTINEL")
                }
                _ => panic!("unknown synthetic case"),
            }
            observed.lock().unwrap().push(request);
            let content = if case == "core_malformed_json" {
                "```json\n{RAW_REJECTED_RESPONSE_SENTINEL}\n```".to_owned()
            } else {
                format!("```json\n{response}\n```")
            };
            let body = json!({"model":"offline-fixture","choices":[{"message":{"content":content}}],"usage":{"prompt_tokens":1,"completion_tokens":1}}).to_string();
            socket
                .write_all(
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                    .as_bytes(),
                )
                .await
                .unwrap();
        }
    });
    let root = audit_test_work();
    std::fs::create_dir_all(&root)?;
    let mut command = tokio::process::Command::new(std::env::current_exe()?);
    command
        .args([
            "--exact",
            "bridge::bridge::tests::core_auxiliary_loopback_admission_and_four_attempt_core_bound",
            "--nocapture",
        ])
        .env_clear()
        .env(CHILD, &root)
        .env("OPENAI_BASE", endpoint)
        .env("OPENAI_KEY", "offline-fixture-not-a-secret")
        .kill_on_drop(true);
    let result = tokio::time::timeout(std::time::Duration::from_secs(60), command.output()).await?;
    worker.abort();
    let result = result?;
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    let requests = requests.lock().unwrap();
    assert_eq!(
        requests.len(),
        CORE_LOOPBACK_AUX.len() + 4 * CORE_LOOPBACK_BAD.len()
    );
    for case in CORE_LOOPBACK_AUX.into_iter().chain(CORE_LOOPBACK_BAD) {
        let count = requests
            .iter()
            .filter(|request| {
                let user: Value =
                    serde_json::from_str(request["messages"][1]["content"].as_str().unwrap())
                        .unwrap();
                user["case"] == case
            })
            .count();
        assert_eq!(
            count,
            if case.starts_with("aux_") { 1 } else { 4 },
            "{case}"
        );
    }
    for request in requests.iter() {
        assert!(
            !request
                .to_string()
                .contains("RAW_REJECTED_RESPONSE_SENTINEL")
        );
        assert!(!request.to_string().contains("offline-fixture-not-a-secret"));
    }
    std::fs::remove_dir_all(root)?;
    Ok(())
}

async fn core_auxiliary_loopback_child() -> Result<()> {
    use crate::runtime::{circuit::Circuit, llm::LlmClient};
    let root =
        std::path::PathBuf::from(std::env::var_os("NLSPEC_BRIDGE_CORE_LOOPBACK_CHILD").unwrap());
    let repo = root.join("repository");
    let output = root.join("output");
    tokio::fs::create_dir_all(&repo)
        .await
        .context("loopback child repository directory")?;
    tokio::fs::create_dir_all(&output)
        .await
        .context("loopback child output directory")?;
    let circuit = Circuit::open(&repo, Default::default())
        .await
        .context("loopback child circuit open")?;
    let llm = LlmClient::from_environment_with_limit(&repo, &output, "offline-fixture", circuit, 1)
        .await
        .context("loopback child LLM client")?;
    let (task, prompts, candidate) = provenance_fixture()?;
    let input = GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &[],
    };
    for case in CORE_LOOPBACK_AUX {
        let response: SourceResponse = llm
            .json_validated(
                case,
                "Synthetic core schema; optional public auxiliary audit.",
                &json!({"case":case}),
                SourceResponse::validate_core,
            )
            .await
            .with_context(|| format!("loopback JSON case {case}"))?;
        assert_eq!(response.source, candidate.spec.as_str());
        let receipt = PublicAuditReceipt::from_response(&input, &candidate.nlfp, response, None)?;
        assert_eq!(
            receipt.audit_status,
            match case {
                "aux_missing" | "aux_outer_explanation_missing_audit" => AuditStatus::Missing,
                "aux_valid" | "aux_outer_candidates" => AuditStatus::StructurallyValidated,
                _ => AuditStatus::Unresolved,
            }
        );
        assert_eq!(
            receipt.untrusted_outer_auxiliary.status,
            if case.starts_with("aux_outer_") {
                OuterAuxiliaryStatus::Unresolved
            } else {
                OuterAuxiliaryStatus::Absent
            }
        );
        assert_eq!(
            receipt.untrusted_outer_auxiliary.fields.is_empty(),
            !case.starts_with("aux_outer_")
        );
        receipt.save(&root, &task, &candidate)?;
        assert_eq!(
            PublicAuditReceipt::read(&receipt_path(&root, &task, &candidate, &receipt)?)?
                .audit_reason_code,
            receipt.audit_reason_code
        );
    }
    for case in CORE_LOOPBACK_BAD {
        let result: Result<SourceResponse> = llm
            .json_validated(
                case,
                "Synthetic core schema; optional public auxiliary audit.",
                &json!({"case":case}),
                SourceResponse::validate_core,
            )
            .await;
        let error = result
            .err()
            .expect("invalid core must exhaust, never emit fallback source");
        assert!(format!("{error:#}").contains("exhausted after 4 format attempts"));
    }
    for entry in std::fs::read_dir(output.join("physical-calls"))? {
        let record: Value = serde_json::from_slice(&std::fs::read(entry?.path())?)?;
        let role = record["role"].as_str().unwrap();
        assert_eq!(record["http_status"], 200);
        if role.starts_with("aux_") {
            assert_eq!(record["format_attempt"], 1);
            assert_eq!(
                record["format_status"], "valid",
                "core-only transport result; auxiliary status is separately persisted"
            );
        } else if role == "core_malformed_json" {
            assert!(
                record["parse_diagnostic"]
                    .as_str()
                    .unwrap()
                    .starts_with("json_Syntax_error at line")
            );
        } else {
            let diagnostic = record["parse_diagnostic"].as_str().unwrap();
            assert_eq!(
                diagnostic,
                match role {
                    "core_unsafe" => "spec_source_safety",
                    "core_no_declaration" => "spec_source_schema",
                    _ => "schema_deserialization_failed",
                }
            );
        }
        assert!(!record.to_string().contains("offline-fixture-not-a-secret"));
    }
    Ok(())
}

/// The child has explicit loopback transport settings and an empty config directory.
/// Runtime::new checks Lean readiness; every model response comes from the parent.
fn offline_stage_request(request: &Value) -> Result<Value> {
    fn visit(value: &Value) -> Option<Value> {
        if value["operation"].is_string() && value["stage_contract"].is_object() {
            return Some(value.clone());
        }
        match value {
            Value::Array(items) => items.iter().find_map(visit),
            Value::Object(fields) => fields.values().find_map(visit),
            Value::String(text) => serde_json::from_str::<Value>(text)
                .ok()
                .and_then(|v| visit(&v)),
            _ => None,
        }
    }
    visit(request).context("offline model request missing stage contract")
}

#[tokio::test]
#[ignore = "legacy 17-role offline fixture; paper workflow uses input-only proposals and round-level refinement"]
async fn runtime_fake_model_multistage_boundaries() -> Result<()> {
    const CHILD: &str = "NLSPEC_BRIDGE_OFFLINE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        return runtime_fixture_child().await;
    }
    use std::sync::Mutex;
    use tokio::{
        io::{AsyncReadExt, AsyncWriteExt},
        net::TcpListener,
    };
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let endpoint = format!("http://{}/v1", listener.local_addr()?);
    let requests = Arc::new(Mutex::new(Vec::<Value>::new()));
    let observed = requests.clone();
    let worker = tokio::spawn(async move {
        let mut counts = std::collections::BTreeMap::<String, usize>::new();
        while let Ok((mut socket, _)) = listener.accept().await {
            let mut bytes = Vec::new();
            let mut buffer = [0; 8192];
            let (header_end, length) = loop {
                let size = socket.read(&mut buffer).await.unwrap();
                assert!(size > 0);
                bytes.extend_from_slice(&buffer[..size]);
                if let Some(at) = bytes.windows(4).position(|s| s == b"\r\n\r\n") {
                    let header = String::from_utf8_lossy(&bytes[..at]);
                    let length: usize = header
                        .lines()
                        .find_map(|line| {
                            line.to_ascii_lowercase()
                                .strip_prefix("content-length:")
                                .map(|s| s.trim().parse().unwrap())
                        })
                        .unwrap();
                    break (at + 4, length);
                }
            };
            while bytes.len() < header_end + length {
                let size = socket.read(&mut buffer).await.unwrap();
                assert!(size > 0);
                bytes.extend_from_slice(&buffer[..size]);
            }
            let request: Value =
                serde_json::from_slice(&bytes[header_end..header_end + length]).unwrap();
            let user: Value = offline_stage_request(&request).unwrap();
            let operation = user["operation"].as_str().unwrap();
            let expected_route: &[u8] = if user["stage_contract"]["role"] == "user_simulator" {
                b"POST /v1/chat/completions "
            } else {
                b"POST /v1/responses "
            };
            assert!(
                bytes.starts_with(expected_route),
                "unexpected route for {operation}: {}",
                String::from_utf8_lossy(&bytes[..header_end])
                    .lines()
                    .next()
                    .unwrap_or("unknown")
            );
            let count = counts.entry(operation.to_owned()).or_default();
            *count += 1;
            let answer = match (operation, *count) {
                (
                    "select relevant provided skill IDs within the supplied limit; empty only when none applies",
                    1,
                ) => json!(["unknown"]),
                (
                    "select relevant provided skill IDs within the supplied limit; empty only when none applies",
                    2,
                ) => json!(["known", "known"]),
                (
                    "select relevant provided skill IDs within the supplied limit; empty only when none applies",
                    _,
                ) => json!(["known"]),
                (
                    "encode public NL as a complete paper-style natural-language formalization plan",
                    1,
                ) => json!({"text":""}),
                (
                    "encode public NL as a complete paper-style natural-language formalization plan",
                    _,
                ) => {
                    json!({"text":"public guard: every k equal to x has implementation k equal to x"})
                }
                (CANDIDATE_OPERATION, 1) => {
                    // Missing optional audit retains this SAME first source,
                    // without a format retry. Core/Lean repair is independent.
                    json!({"source":"def problem_spec (implementation : Nat → Nat) (x : Nat) : Prop := ∀ k : Nat, k = x → implementation k = Unknown.bridge_missing"})
                }
                (CANDIDATE_OPERATION, _) => protocol_spec_response(
                    &user["input"]["context"],
                    "def problem_spec (implementation : Nat → Nat) (x : Nat) : Prop := ∀ k : Nat, k = x → implementation k = Unknown.bridge_missing",
                ),
                (REPAIR_OPERATION, 1) => protocol_spec_response(
                    &user["input"]["context"],
                    "def unrelated : Prop := True",
                ),
                (REPAIR_OPERATION, 2) => protocol_spec_response(
                    &user["input"]["context"],
                    user["input"]["context"]["candidate"]["spec"]
                        .as_str()
                        .unwrap(),
                ),
                (REPAIR_OPERATION, 3) => protocol_spec_response(
                    &user["input"]["context"],
                    "def problem_spec (implementation : Nat → Nat) (x : Nat) : Prop := ∀ k : Nat, k = x → implementation k = x",
                ),
                (REPAIR_OPERATION, _) => protocol_spec_response(
                    &user["input"]["context"],
                    "def problem_spec (implementation : Nat → Nat) (_x : Nat) : Prop := ∀ y, implementation y = y",
                ),
                ("reconstruct a complete paper-style natural-language formalization plan", _) => {
                    json!({"text":"training reconstruction"})
                }
                ("determine each point's expected truth from public wording alone", _) => {
                    assert_eq!(
                        user["input"]["points"],
                        json!([
                            {"index":0,"point":{"arguments":[0],"output":0}},
                            {"index":1,"point":{"arguments":[0],"output":1}},
                        ])
                    );
                    assert!(user["input"].get("candidate").is_none());
                    json!({"rows":[
                        {"index":0,"truth":true,"public_basis":"For every k equal to x require implementation k equal to x","derivation":"At zero the obligation holds for output zero."},
                        {"index":1,"truth":null,"public_basis":null,"derivation":null},
                    ]})
                }
                (
                    "learn one compact reusable lesson from the supplied typed training feedback; do not weaken semantics",
                    _,
                ) => {
                    let payload = &user["input"]["context"];
                    if payload["public_counterexamples"]
                        .as_array()
                        .is_some_and(|points| !points.is_empty())
                    {
                        let points = payload["public_counterexamples"].as_array().unwrap();
                        assert_eq!(points.len(), 1);
                        assert_eq!(points[0]["public_expected_truth"], true);
                        assert_eq!(points[0]["candidate_proposition_truth"], false);
                        assert!(!payload.to_string().contains("point_audit"));
                        assert!(!payload.to_string().contains("reference-secret"));
                        json!({"lesson":{"channel":"computable","mechanism":"added arithmetic changes the relation","rule":"check the exact public output obligation","apply_when":"the candidate adds an offset","do_not_apply_when":"the public contract requires that offset"}})
                    } else {
                        json!({"lesson":{"channel":"compilation","mechanism":"unsupported helper identifier","rule":"check helper names against reviewed APIs","apply_when":"a helper name is not in scope","do_not_apply_when":"the public contract is incomplete"}})
                    }
                }
                (REVIEW_OPERATION, _) => json!({"status":"pass","findings":[],"correction":null}),
                (operation, _)
                    if operation.starts_with("refine compact reusable prompts and skills") =>
                {
                    json!({"prompts":{"encoder":"learned encoder","generator":"learned generator","decoder":"learned decoder"},"skill_updates":[{"id":"known","content":"preserve public guard and quantifier"}]})
                }
                (
                    "judge final specification against intended behavior with ground-truth Lean and reference program",
                    count,
                ) => {
                    json!({"equivalent":match count {1|2|5=>json!(true),3|4|6=>json!(false),_=>Value::Null},"explanation":"isolated evaluation only"})
                }
                (
                    "judge agreement with intended behavior using public task and reference program",
                    count,
                ) => {
                    json!({"equivalent":match count {1|2|5=>json!(true),3|4|6=>json!(false),_=>Value::Null},"explanation":"training comparison only"})
                }
                (
                    "independently challenge intended-behavior PASS using public task and reference program",
                    _,
                ) => json!({"equivalent":true,"explanation":"no counterexample found"}),
                ("answer this point query from isolated reference; null if unknown", _) => {
                    json!({"answer":null})
                }
                (
                    "propose independent fixed positive/negative point tests; labels will be Lean checked",
                    count,
                ) => {
                    if count == 1 {
                        json!({"positive":[{"arguments":[0],"output":0}],"negative":[{"arguments":[0],"output":0}]})
                    } else {
                        json!({"positive":[],"negative":[{"arguments":[0],"output":1}]})
                    }
                }
                _ => panic!("unexpected offline operation {operation}"),
            };
            let chat = request.get("messages").is_some();
            observed.lock().unwrap().push(request);
            let content = format!("```json\n{answer}\n``` ");
            let body = if chat {
                json!({"model":"offline-fixture", "choices":[{"message":{"content":content}}],"usage":{"prompt_tokens":1,"completion_tokens":1}})
            } else {
                json!({"id":format!("resp_{}", observed.lock().unwrap().len()),"object":"response","created_at":0,"status":"completed","model":"offline-fixture","output":[{"type":"message","id":"msg_1","role":"assistant","status":"completed","content":[{"type":"output_text","text":content,"annotations":[]}]}],"usage":{"input_tokens":1,"output_tokens":1,"total_tokens":2}})
            }.to_string();
            socket
                .write_all(
                    format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    )
                    .as_bytes(),
                )
                .await
                .unwrap();
        }
    });
    let result = tokio::process::Command::new(std::env::current_exe()?)
        .args([
            "--exact",
            "bridge::bridge::tests::runtime_fake_model_multistage_boundaries",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .env("OPENAI_BASE", endpoint)
        .env("OPENAI_KEY", "offline-not-a-credential")
        .output()
        .await?;
    worker.abort();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    let requests = requests.lock().unwrap();
    let review_count = requests
        .iter()
        .filter(|request| {
            let data: Value = offline_stage_request(request).unwrap();
            data["operation"] == REVIEW_OPERATION
        })
        .count();
    assert_eq!(
        review_count, 5,
        "decode, empty-skill decode and three successful repair emissions are independently reviewed"
    );
    assert!(
        requests.len() >= 25 + review_count,
        "includes the reference-blind public grounding and subsequent lesson request; Rig may add tool-continuation requests"
    );
    let repair_count = requests
        .iter()
        .filter(|r| {
            let data: Value = offline_stage_request(r).unwrap();
            data["operation"] == REPAIR_OPERATION
        })
        .count();
    assert_eq!(
        repair_count, 4,
        "one malformed repair, one no-op, one fix and one shape repair; no metadata-induced retries"
    );
    let fixed_requests: Vec<Value> = requests.iter().filter_map(|request| {
        let data: Value = offline_stage_request(request).ok()?;
        (data["operation"] == "propose independent fixed positive/negative point tests; labels will be Lean checked").then_some(data)
    }).collect();
    assert!(
        fixed_requests[1]
            .to_string()
            .contains("rust-native-fixed-recovery/v1")
    );
    assert!(
        fixed_requests[1]
            .to_string()
            .contains("opposite proposed label false")
    );
    for request in requests.iter() {
        let data: Value = offline_stage_request(request)?;
        let user = serde_json::to_string(&data)?;
        let operation = data["operation"].as_str().unwrap();
        if data["stage_contract"]["role"] != "user_simulator" {
            assert_eq!(request["store"], false);
            assert_eq!(request["reasoning"]["effort"], "high");
            assert!(request["tools"].to_string().contains("think"));
            if matches!(
                data["stage_contract"]["role"].as_str(),
                Some("candidate" | "repair" | "semantic_correction")
            ) {
                assert!(request["tools"].to_string().contains("check_public_lean"));
            } else {
                assert!(!request["tools"].to_string().contains("check_public_lean"));
            }
            if data["stage_contract"]["role"] == "proof" {
                assert!(
                    request["tools"]
                        .to_string()
                        .contains("check_exact_lean_proof")
                );
            } else {
                assert!(
                    !request["tools"]
                        .to_string()
                        .contains("check_exact_lean_proof")
                );
            }
        }
        assert_eq!(data["stage_contract"]["owner"], "runtime");
        assert_eq!(data["stage_contract"]["can_replace_stage"], false);
        let expected_artifact = match data["stage_contract"]["role"].as_str().unwrap() {
            "encode" => "public_nlfp",
            "candidate" | "repair" | "semantic_correction" => "specification_source",
            "learning" => "learning_lesson",
            "aggregate" => "aggregate_update",
            "reconstruction" => "training_reconstruction",
            _ => "operation_schema",
        };
        assert_eq!(
            data["stage_contract"]["expected_artifact"],
            expected_artifact
        );
        if matches!(
            data["stage_contract"]["role"].as_str(),
            Some("candidate" | "repair" | "semantic_correction" | "public_semantic_reviewer")
        ) {
            let contract = if data["stage_contract"]["role"] == "public_semantic_reviewer" {
                &data["input"]["artifact_contract"]
            } else {
                &data["input"]["context"]["artifact_contract"]
            };
            assert_eq!(
                contract["input_scope"],
                "supplied_arguments_unless_public_cross_input_obligation"
            );
            assert_eq!(
                contract["output_obligation_review"],
                json!([
                    "connected_output",
                    "required_boolean_directions",
                    "nonvacuous_public_domain"
                ])
            );
        }
        if data["stage_contract"]["role"] == "learning" {
            let context = &data["input"]["context"];
            let points = context["public_counterexamples"].as_array().unwrap();
            if points.is_empty() {
                assert_eq!(context["failed_channels"], json!(["compilation"]));
                // This fixture's shape rejection need not yield a compiler error line.
                assert!(context.get("public_compiler_diagnostic").is_some());
            } else {
                assert_eq!(context["failed_channels"], json!(["computable"]));
                assert_eq!(points.len(), 1);
                assert!(context["public_compiler_diagnostic"].is_null());
            }
            assert!(context.get("feedback").is_none());
        }
        if data["stage_contract"]["role"] == "aggregate" {
            let context = &data["input"]["context"];
            assert!(context.get("records").is_none());
            assert!(context.get("bundle").is_none());
            assert_eq!(context["lessons"][0]["channel"], "compilation");
            let contract = context["aggregation_contract"]
                .as_str()
                .expect("aggregation must receive its operation-scoped duties");
            for duty in [
                "Initial generation",
                "Compiler or validated-point repair",
                "Public semantic correction",
            ] {
                assert!(contract.contains(duty));
            }
        }
        if data["stage_contract"]["role"] == "test_generation" {
            let policy = data["input"]["context"]["test_polarity_contract"]
                .as_str()
                .expect("caller-owned point-polarity policy must reach test generation");
            assert!(policy.contains("A correct Boolean `false` output is a POSITIVE point."));
            assert!(policy.contains("wrong Boolean `true` output can be a NEGATIVE point."));
        }
        if operation
            == "judge final specification against intended behavior with ground-truth Lean and reference program"
            || operation == "answer this point query from isolated reference; null if unknown"
            || operation
                == "propose independent fixed positive/negative point tests; labels will be Lean checked"
        {
            assert!(user.contains("PRIVATE_EVAL_SENTINEL"));
        } else if operation
            != "independently challenge intended-behavior PASS using public task and reference program"
        {
            assert!(!user.contains("PRIVATE_EVAL_SENTINEL"));
        }
        if matches!(
            operation,
            "judge agreement with intended behavior using public task and reference program"
                | "judge final specification against intended behavior with ground-truth Lean and reference program"
                | "independently challenge intended-behavior PASS using public task and reference program"
        ) {
            assert!(user.contains("PRIVATE_PROGRAM_SENTINEL"));
            assert!(user.contains("intent_alignment_contract"));
        } else {
            assert!(!user.contains("PRIVATE_PROGRAM_SENTINEL"));
        }
        if matches!(
            operation,
            "reconstruct a complete paper-style natural-language formalization plan"
                | "judge agreement with intended behavior using public task and reference program"
                | "judge final specification against intended behavior with ground-truth Lean and reference program"
                | "independently challenge intended-behavior PASS using public task and reference program"
                | "answer this point query from isolated reference; null if unknown"
                | "propose independent fixed positive/negative point tests; labels will be Lean checked"
        ) {
            assert!(user.contains("reviewed_module_sources"));
            assert!(user.contains("inductive fibonacci_non_computable"));
            assert!(
                user.contains("Init.Data.Char.Basic") && user.contains("c.isUpper || c.isLower")
            );
            assert!(!user.contains("Ground-truth implementation"));
        }
        if matches!(
            operation,
            "encode public NL as a complete paper-style natural-language formalization plan"
                | CANDIDATE_OPERATION
                | REPAIR_OPERATION
        ) {
            assert!(!user.contains("reviewed_module_sources"));
        }
        if operation == REVIEW_OPERATION {
            let input = &data["input"];
            assert!(input["public_task"].is_object());
            assert!(input["candidate_source"].is_string());
            for forbidden in [
                "feedback",
                "skills",
                "reference_specification",
                "training_reference",
            ] {
                assert!(input.get(forbidden).is_none());
            }
            assert!(
                !user.contains("skill body marker") && !user.contains("PRIVATE_TRAIN_SENTINEL")
            );
            let system = request["instructions"]
                .as_str()
                .or_else(|| request["messages"][0]["content"].as_str())
                .unwrap();
            assert!(!system.contains("learned generator") && !system.contains("learned decoder"));
        }
        if operation == CANDIDATE_OPERATION || operation == REPAIR_OPERATION {
            assert!(user.contains("learned generator") && user.contains("learned decoder"));
            let context = &data["input"]["context"];
            let schema: Value = serde_json::from_str(data["response_schema"].as_str().unwrap())?;
            assert_eq!(
                schema["audit"]["context_sha256"],
                context["audit_context_sha256"]
            );
            assert_eq!(
                schema["audit"]["previous_source_sha256"],
                context["previous_source_sha256"]
            );
            assert!(context["public_clauses"].is_array());
            assert_eq!(context["public_clauses"][0]["id"], "public-clause-0001");
            assert_eq!(context["audit_context_sha256"].as_str().unwrap().len(), 64);
            assert_eq!(
                context["public_lean_string_context"]["unavailable"],
                json!([])
            );
            if context["public_context"]["skills"]
                .as_array()
                .unwrap()
                .is_empty()
            {
                assert!(!user.contains("skill body marker"));
            } else {
                assert!(user.contains("skill body marker"));
            }
            assert!(!user.contains("PRIVATE_TRAIN_SENTINEL"));
        }
        if operation == REPAIR_OPERATION {
            let context = &data["input"]["context"];
            if context["prior_audit_status"] == "structurally_validated" {
                assert!(context["previous_public_audit"].is_object());
            } else {
                assert!(context["previous_public_audit"].is_null());
                assert!(matches!(
                    context["prior_audit_status"].as_str(),
                    Some("missing" | "unresolved")
                ));
            }
            assert_eq!(
                data["input"]["context"]["previous_source_sha256"]
                    .as_str()
                    .unwrap()
                    .len(),
                64
            );
            assert!(user.contains("not a semantic counterexample"));
            if user.contains("adapter declaration shape mismatch") {
                assert!(user.contains("Preserve the entire intended predicate"));
                assert!(user.contains("∀ y, implementation y = y"));
            } else {
                assert!(
                    user.contains("Unknown.bridge_missing") && user.contains("unknownIdentifier")
                );
            }
        }
    }
    Ok(())
}
async fn runtime_fixture_child() -> Result<()> {
    use crate::runtime::{
        circuit::{Circuit, now_ms},
        llm::LlmClient,
    };
    let root = std::env::temp_dir().join(format!(
        "nlspec-bridge-offline-{}-{}",
        std::process::id(),
        now_ms()
    ));
    std::fs::create_dir_all(&root)?;
    let circuit = Circuit::open(&root, Default::default()).await?;
    // .env lookup is only in this new empty fixture directory.
    let output = root.join("output");
    std::fs::create_dir_all(&output)?;
    let llm =
        LlmClient::from_environment(&root, &output, "offline-fixture", circuit.clone()).await?;
    let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .canonicalize()?;
    let adapter = BridgeAdapter {
        fast: false,
        runtime: Arc::new(Runtime::new(llm, &repository, root.join("lean")).await?),
    };
    // Same production declaration checker used by both Bridge and Matrix.
    // An unused explicit argument is valid: global predicates are not rewritten
    // to pointwise predicates. Definitional aliases and dependent types elaborate.
    for (signature, source, accepted) in [
        (
            "def implementation (s : String) : String",
            "def publicPrepend (c : Char) (s : String) : String := String.mk (c :: s.toList)\ndef publicRoundtrip (piece : List Char) : (String.mk piece).toList = piece := rfl\ndef publicUnicode : publicPrepend 'λ' \"\" = \"λ\" := rfl\ndef problem_spec (f : String → String) (s : String) : Prop := f s = String.mk s.toList",
            true,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x",
            true,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec (f : Nat → Nat) : Prop := ∀ x, f x = x",
            false,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec : Prop := True",
            false,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec (f : Nat → Nat) (_x : Nat) : Prop := ∀ y, f y = y",
            true,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec (f : Nat → Nat) {x : Nat} : Prop := f x = x",
            false,
        ),
        (
            "def implementation (x : Nat) : Nat",
            "def problem_spec (f : Nat → Nat) (x : Int) : Prop := True",
            false,
        ),
        (
            "def implementation (x y : Nat) : Nat",
            "abbrev Input := Nat\ndef problem_spec (f : Input → Input → Input) (x y : Input) : Prop := f x y = x + y",
            true,
        ),
        (
            "def implementation (n : Nat) (i : Fin n) : Fin n",
            "def problem_spec (f : (n : Nat) → Fin n → Fin n) (n : Nat) (i : Fin n) : Prop := f n i = i",
            true,
        ),
    ] {
        let checked = adapter
            .runtime
            .check(
                &["import Mathlib".into()],
                source,
                &declaration_check(signature)?,
                false,
            )
            .await?;
        assert_eq!(
            checked.ok, accepted,
            "shape check: {source}\n{}",
            checked.diagnostic
        );
        if !accepted {
            assert!(checked.definitive_rejection);
        }
    }
    let config: Config = serde_json::from_value(json!({
        "schema": SCHEMA, "dataset":"offline", "source_revision":"offline", "model":"offline-fixture", "prover_model":"offline-fixture", "adapter_revision":REVISION,
        "condition":"full", "paper_protocol":false, "folds":2, "rounds":1, "only_folds":[0], "shuffle_seed":0, "few_shot_count":1, "fixed_positive":1,"fixed_negative":1,"training_positive":1,"training_negative":1,"allow_partial_fixed":true,
        "budgets":Budgets::default()
    }))?;
    let scope = Scope {
        config: &config,
        fold: 0,
        round: 1,
    };
    let task = PublicTask::new(
        "offline-public",
        "For every k equal to x require implementation k equal to x",
        "def implementation (x : Nat) : Nat",
        vec![n("import CleverImports")],
    )?;
    let prompts = Prompts {
        encoder: n("learned encoder"),
        generator: n("learned generator"),
        decoder: n("learned decoder"),
    };
    let skills = vec![Skill {
        id: n("known"),
        content: n("skill body marker"),
    }];
    let input = || GenerationInput {
        task: &task,
        prompts: &prompts,
        skills: &skills,
    };
    adapter
        .reconstruct(
            scope,
            ReconstructionInput {
                task: &task,
                prompts: &prompts,
                reference_spec: "PRIVATE_TRAIN_SENTINEL",
            },
        )
        .await?;
    let nlfp = adapter.encode(scope, input()).await?;
    let spec = adapter.decode_with_skills(scope, input(), &nlfp).await?;
    // The legacy name delegates to the same core admission and optional-audit
    // protocol, with intentional empty selection, never invented provenance.
    let legacy = adapter.decode(scope, &task, &prompts, &nlfp).await?;
    assert_eq!(legacy, spec);
    let candidate = Candidate { nlfp, spec };
    let compilation = adapter.compile(scope, &task, &candidate).await?;
    assert!(matches!(compilation, Evidence::Fail { .. }));
    let feedback = Feedback {
        alignment: Evidence::NotAttempted {
            reason: n("independent evaluation excluded"),
        },
        compilation,
        computable: None,
        canonical: None,
    };
    let noop = adapter
        .repair(scope, input(), &candidate, &feedback)
        .await?;
    assert_eq!(noop, candidate);
    let noop_compilation = adapter.compile(scope, &task, &noop).await?;
    assert!(
        matches!(noop_compilation, Evidence::Fail { .. }),
        "an unchanged failed source remains rejected"
    );
    let repaired = adapter.repair(scope, input(), &noop, &feedback).await?;
    assert!(repaired.spec.as_str().contains("∀ k : Nat, k = x →"));
    assert_eq!(repaired.nlfp, candidate.nlfp);
    let emitted = PublicAuditReceipt::load(
        &adapter.runtime.work,
        &task,
        &candidate,
        Some(&json_sha256(&(&input(), &candidate.nlfp))?),
    )?;
    assert_eq!(
        emitted.selected_skills,
        vec![json!({"id":"known",
        "content_sha256":sha256(b"skill body marker")?})]
    );
    assert_eq!(emitted.validation_scope, AUDIT_SCOPE);
    let legacy_receipt = PublicAuditReceipt::load(
        &adapter.runtime.work,
        &task,
        &candidate,
        Some(&json_sha256(&(
            GenerationInput {
                task: &task,
                prompts: &prompts,
                skills: &[],
            },
            &candidate.nlfp,
        ))?),
    )?;
    assert!(legacy_receipt.selected_skills.is_empty());
    let reloaded = PublicAuditReceipt::load(
        &adapter.runtime.work,
        &task,
        &repaired,
        Some(&json_sha256(&(&input(), &candidate.nlfp))?),
    )?;
    assert_eq!(
        reloaded.previous_source_sha256.as_deref(),
        Some(sha256(candidate.spec.as_str().as_bytes())?.as_str())
    );
    assert!(reloaded.previous_audit_sha256.is_some());
    assert_eq!(reloaded.audit_status, AuditStatus::Unresolved);
    assert_eq!(reloaded.audit_reason_code, "audit_parent_unresolved");
    assert!(
        reloaded.audit.is_none(),
        "unknown ancestry is not a verified repair ledger"
    );
    let global = Candidate {
        nlfp: n("global identity for every input"),
        spec: n(
            "def problem_spec (implementation : Nat → Nat) : Prop := ∀ y, implementation y = y",
        ),
    };
    save_protocol_candidate(&adapter.runtime.work, input(), &global)?;
    let global_feedback = Feedback {
        alignment: unknown("independent judge inaccessible"),
        compilation: adapter.compile(scope, &task, &global).await?,
        computable: None,
        canonical: None,
    };
    assert!(matches!(global_feedback.compilation, Evidence::Fail { .. }));
    let global_repaired = adapter
        .repair(scope, input(), &global, &global_feedback)
        .await?;
    assert!(
        global_repaired
            .spec
            .as_str()
            .contains("∀ y, implementation y = y")
    );
    assert!(matches!(
        adapter.compile(scope, &task, &global_repaired).await?,
        Evidence::Pass { .. }
    ));
    let lesson = adapter
        .legacy_suggest_for_tests(scope, Phase::Library, &task, &candidate, &feedback)
        .await?;
    let bundle = Bundle {
        fold: 0,
        round: 1,
        training_ids: vec!["training-only".into()],
        prompts,
        skills,
    };
    let unknown_feedback = Feedback {
        compilation: unknown("checker inconclusive"),
        ..feedback.clone()
    };
    assert_eq!(
        adapter
            .legacy_suggest_for_tests(scope, Phase::Library, &task, &candidate, &unknown_feedback)
            .await?
            .as_str(),
        NO_NEW_LESSON
    );
    for (evidence, suggestion) in [
        (unknown_feedback, lesson.clone()),
        (feedback.clone(), n(NO_NEW_LESSON)),
    ] {
        let unchanged = adapter
            .aggregate(
                scope,
                Phase::Library,
                &bundle,
                &[TrainingRecord {
                    task_id: "training-only".into(),
                    candidate: Some(candidate.clone()),
                    feedback: Some(evidence),
                    suggestion: Some(suggestion),
                    error: None,
                }],
            )
            .await?;
        assert_eq!(unchanged.prompts, bundle.prompts);
        assert!(unchanged.skill_updates.is_empty());
    }
    adapter
        .aggregate(
            scope,
            Phase::Library,
            &bundle,
            &[TrainingRecord {
                task_id: "training-only".into(),
                candidate: Some(candidate),
                feedback: Some(feedback),
                suggestion: Some(lesson),
                error: None,
            }],
        )
        .await?;
    let reference = Reference::new(
        n("offline"),
        n("PRIVATE_EVAL_SENTINEL"),
        Some(n("PRIVATE_PROGRAM_SENTINEL")),
    );
    for expected in ["pass", "fail", "unknown"] {
        let evidence = adapter
            .evaluate(
                scope,
                Channel::Alignment,
                EvaluationInput {
                    task: &task,
                    reference: &reference,
                    candidate: &repaired.spec,
                    fixed: None,
                },
            )
            .await?;
        assert_eq!(serde_json::to_value(evidence)?["status"], expected);
        let evidence = adapter
            .alignment(
                scope,
                &AlignmentInput {
                    task: &task,
                    reference_spec: "PRIVATE_TRAIN_SENTINEL",
                    reference_program: Some("PRIVATE_PROGRAM_SENTINEL"),
                    candidate: &repaired,
                },
            )
            .await?;
        assert_eq!(serde_json::to_value(evidence)?["status"], expected);
    }
    // Intentionally inconsistent synthetic proposals test diagnostic durability,
    // never a reference-generated production candidate or a live model run.
    let fixed_reference = Reference::new(
        n("offline"),
        n("-- PRIVATE_EVAL_SENTINEL\ndef problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x"),
        None,
    );
    let error = adapter
        .prepare_fixed(&config, &task, &fixed_reference, 0, None)
        .await
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("fixed suite unavailable; preparation diagnostics:")
    );
    let artifacts = std::fs::read_dir(adapter.runtime.work.join("fixed-preparation-diagnostics"))?
        .collect::<std::io::Result<Vec<_>>>()?;
    assert_eq!(artifacts.len(), 1);
    let diagnostic: Value = serde_json::from_slice(&std::fs::read(artifacts[0].path())?)?;
    assert_eq!(diagnostic["status"], "unavailable");
    assert_eq!(
        diagnostic["cases"][0]["point"],
        json!({"arguments":[0],"output":0})
    );
    assert_eq!(diagnostic["cases"][0]["proposed_positive"], true);
    assert_eq!(
        diagnostic["cases"][0]["reference_evidence"]["status"],
        "pass"
    );
    assert_eq!(diagnostic["cases"][1]["proposed_positive"], false);
    assert_eq!(
        diagnostic["cases"][1]["reference_evidence"]["status"],
        "fail"
    );
    assert_eq!(
        diagnostic["cases"][0]["reference_status"],
        "proved_matching"
    );
    assert_eq!(
        diagnostic["cases"][1]["reference_status"],
        "proved_opposite"
    );
    assert_eq!(diagnostic["cases"][1]["reference_truth"], true);
    for case in diagnostic["cases"].as_array().unwrap() {
        assert!(
            std::path::Path::new(case["reference_evidence"]["receipt"].as_str().unwrap()).is_file()
        );
        let journal = std::path::Path::new(
            case["point_audit_receipt"]
                .as_str()
                .expect("exact point audit link missing"),
        );
        assert!(
            journal.is_file(),
            "case linked a directory or nonexistent receipt"
        );
        let point_audit: Value = serde_json::from_slice(&std::fs::read(journal)?)?;
        assert_eq!(point_audit["schema"], "rust-native-point-proof/v1");
        assert_eq!(point_audit["point"], case["point"]);
        assert_eq!(point_audit["truth"], true);
        assert_eq!(point_audit["status"], "proven");
    }
    // Identical point values in separate proposals still have distinct invocation
    // receipts, including the rejected proposed-negative case.
    assert_ne!(
        diagnostic["cases"][0]["point_audit_receipt"],
        diagnostic["cases"][1]["point_audit_receipt"]
    );
    assert!(!diagnostic.to_string().contains("PRIVATE_EVAL_SENTINEL"));
    let fixed = adapter
        .prepare_fixed(
            &config,
            &task,
            &fixed_reference,
            1,
            Some(&format!("{error:#}")),
        )
        .await?;
    fixed.validate(&config)?;
    assert_eq!(fixed.cases[0].case.id.as_str(), "fixed-carried-0");
    assert!(!fixed.cases[1].case.positive);
    assert_eq!(
        fixed.cases[1].case.input_output.as_str(),
        r#"{"arguments":[0],"output":1}"#
    );
    // Real candidate proofs on fresh public proposals never certify the model's
    // labels. Cover both proposed polarities plus an agreeing later case.
    let public_cases = vec![
        TestCase {
            id: n("unverified-negative"),
            positive: false,
            input_output: n(r#"{"arguments":[0],"output":0}"#),
        },
        TestCase {
            id: n("unverified-positive"),
            positive: true,
            input_output: n(r#"{"arguments":[0],"output":1}"#),
        },
        fixed.cases[0].case.clone(),
    ];
    let identity_candidate = Candidate {
        nlfp: n("synthetic identity at the supplied input"),
        spec: n("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x"),
    };
    let public_evidence = adapter
        .public_test_feedback(scope, &task, &identity_candidate, &public_cases)
        .await?;
    let Evidence::Unknown { reason } = &public_evidence else {
        anyhow::bail!("candidate-only proofs cannot refute the public contract")
    };
    let public_transcript: Value =
        serde_json::from_str(reason.as_str().split_once("retained: ").unwrap().1)?;
    assert_eq!(
        public_transcript["unresolved"][0]["case"]["id"],
        "unverified-negative"
    );
    assert_eq!(public_transcript["unresolved"][0]["proved"], true);
    assert_eq!(
        public_transcript["unresolved"][1]["case"]["id"],
        "unverified-positive"
    );
    assert_eq!(public_transcript["unresolved"][1]["proved"], false);
    assert_eq!(
        public_transcript["checked"][0]["case_id"],
        public_cases[2].id.as_str()
    );
    assert!(
        public_transcript["disagreements"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    for case in public_transcript["unresolved"].as_array().unwrap() {
        assert!(case["reference"].is_null());
        assert!(std::path::Path::new(case["candidate_point_audit"].as_str().unwrap()).is_file());
    }
    let public_feedback = Feedback {
        alignment: Evidence::NotAttempted {
            reason: n("independent alignment excluded"),
        },
        compilation: Evidence::NotAttempted {
            reason: n("public test feedback"),
        },
        computable: Some(public_evidence),
        canonical: None,
    };
    assert!(validate_repair_feedback(&public_feedback).is_err());
    let restored: Feedback = serde_json::from_value(serde_json::to_value(&public_feedback)?)?;
    assert_eq!(restored, public_feedback);

    // A label alone is not evidence. A genuinely global property cannot be
    // established or refuted from this point, and no model fallback is enabled.
    let unresolved = adapter
        .feedback(
            &task,
            "def problem_spec (f : Nat → Nat) (_x : Nat) : Prop := ∀ y, f y = y",
            &public_cases[2..],
            None,
            false,
            false,
        )
        .await?;
    let Evidence::Unknown { reason } = unresolved else {
        anyhow::bail!("an unproved model-only label must remain UNKNOWN")
    };
    let transcript: Value =
        serde_json::from_str(reason.as_str().split_once("retained: ").unwrap().1)?;
    assert!(transcript["checked"].as_array().unwrap().is_empty());
    assert!(transcript["disagreements"].as_array().unwrap().is_empty());
    assert!(
        transcript["unresolved"][0]["reason"]
            .as_str()
            .unwrap()
            .contains("failed search is not FALSE")
    );
    let audit_path = transcript["unresolved"][0]["candidate_point_audit"]
        .as_str()
        .unwrap();
    let audit: Value = serde_json::from_slice(&std::fs::read(audit_path)?)?;
    assert_eq!(audit["status"], "unresolved");
    assert!(audit["truth"].is_null());
    assert!(!audit["attempts"].as_array().unwrap().is_empty());

    // Exercise the production reference-authorized training path with mixed
    // outcomes and duplicate points. Fixtures are not experiment measurements.
    let cases = vec![
        fixed.cases[0].case.clone(),
        TestCase {
            id: n("checked-middle"),
            positive: false,
            input_output: n(r#"{"arguments":[0],"output":2}"#),
        },
        TestCase {
            id: n("reference-rejected"),
            positive: false,
            input_output: fixed.cases[0].case.input_output.clone(),
        },
        fixed.cases[1].case.clone(),
    ];
    let candidate = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x + 1";
    let reference_source = "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x";
    let training_candidate = Candidate {
        nlfp: n("synthetic increment"),
        spec: n(candidate),
    };
    let evidence = adapter
        .computable_feedback(
            scope,
            &ComputableInput {
                task: &task,
                candidate: &training_candidate,
                tests: &cases,
                reference_spec: reference_source,
            },
        )
        .await?;
    let Evidence::Fail { receipt, .. } = evidence else {
        anyhow::bail!("mixed feedback must retain disagreements")
    };
    let transcript: Value = serde_json::from_str(receipt.as_str())?;
    assert_eq!(transcript["checked"][0]["case_id"], "checked-middle");
    assert_eq!(transcript["unresolved"][0]["case_id"], "reference-rejected");
    assert_eq!(
        transcript["disagreements"][0]["case"]["id"],
        cases[0].id.as_str()
    );
    assert_eq!(
        transcript["disagreements"][1]["case"]["id"],
        cases[3].id.as_str()
    );
    for section in ["checked", "disagreements"] {
        for case in transcript[section].as_array().unwrap() {
            for audit in [
                &case["candidate_point_audit"],
                &case["reference"]["point_audit"],
            ] {
                assert!(std::path::Path::new(audit.as_str().unwrap()).is_file());
            }
        }
    }
    let lesson = adapter
        .legacy_suggest_for_tests(
            scope,
            Phase::Library,
            &task,
            &training_candidate,
            &Feedback {
                alignment: unknown("no alignment"),
                compilation: unknown("no compilation"),
                computable: Some(Evidence::Fail {
                    receipt,
                    evidence: n("reference-secret"),
                }),
                canonical: None,
            },
        )
        .await?;
    let lesson: LearningLesson = serde_json::from_str(lesson.as_str())?;
    assert_eq!(lesson.channel, "computable");
    assert_eq!(
        std::fs::read_dir(adapter.runtime.work.join("public-learning-grounding"))?.count(),
        1
    );
    let mut invalid_cases = cases;
    invalid_cases.insert(
        0,
        TestCase {
            id: n("malformed"),
            positive: true,
            input_output: n("invalid JSON"),
        },
    );
    let error = adapter
        .feedback(
            &task,
            candidate,
            &invalid_cases,
            Some(reference_source),
            false,
            false,
        )
        .await
        .unwrap_err();
    let diagnostic = format!("{error:#}");
    assert!(diagnostic.contains("feedback case malformed (index 0)"));
    assert!(diagnostic.contains("checked-middle") && diagnostic.contains("reference-rejected"));
    assert!(diagnostic.contains("candidate_point_audit") && diagnostic.contains("disagreements"));
    assert_eq!(circuit.state().await?.failure_rate(), 0.0);
    let mut readiness_receipts = 0;
    for entry in std::fs::read_dir(adapter.runtime.work.join("public-semantic-review"))? {
        let value: Value = serde_json::from_slice(&std::fs::read(entry?.path())?)?;
        let diagnostic: readiness::CandidateReadiness =
            serde_json::from_value(value["candidate_readiness"].clone())?;
        let context = semantic_review_data(
            &serde_json::from_value(value["public_task"].clone())?,
            &serde_json::from_value(value["nlfp"].clone())?,
            value["source"].as_str().unwrap(),
            json!({}),
        );
        assert!(diagnostic.matches_context(&context)?);
        assert_eq!(diagnostic.state, readiness::ReadinessState::NoIdentifiedGap);
        readiness_receipts += 1;
    }
    assert!(
        readiness_receipts > 0,
        "persisted reviews keep source-bound readiness diagnostics; identical receipts may deduplicate"
    );
    let mut final_decisions = 0;
    for directory in std::fs::read_dir(adapter.runtime.work.join("public-semantic-admission"))? {
        for entry in std::fs::read_dir(directory?.path())? {
            let value: Value = serde_json::from_slice(&std::fs::read(entry?.path())?)?;
            assert_eq!(value["blocked_incomplete"], false);
            assert_eq!(
                value["candidate_readiness"]["source_sha256"],
                value["source_sha256"]
            );
            assert_eq!(
                value["candidate_readiness"]["public_sha256"],
                value["public_sha256"]
            );
            assert_eq!(
                value["candidate_readiness"]["nlfp_sha256"],
                value["nlfp_sha256"]
            );
            final_decisions += 1;
        }
    }
    assert!(
        final_decisions > 0,
        "source consumer writes final admission, independently of review status"
    );
    std::fs::remove_dir_all(root)?;
    Ok(())
}

#[test]
fn public_type_only_signature_accepts_noncomputable_modifier_without_changing_type() -> Result<()> {
    let plain = declaration_check("def implementation (n : Nat) : Bool")?;
    for signature in [
        "noncomputable def implementation (n : Nat) : Bool",
        "noncomputable\n def\timplementation (n : Nat) : Bool",
        "def\nimplementation (n : Nat) : Bool",
    ] {
        assert_eq!(declaration_check(signature)?, plain);
    }
    assert!(
        declaration_check("noncomputable def implementation : Bool")?
            .contains("axiom implementation  : Bool")
    );
    for signature in [
        "defimplementation (n : Nat) : Bool",
        "def implementation_extra (n : Nat) : Bool",
        "def implementation' (n : Nat) : Bool",
        "noncomputableImplementation def implementation (n : Nat) : Bool",
        "unsafe def implementation (n : Nat) : Bool",
    ] {
        assert!(
            declaration_check(signature).is_err(),
            "accepted wrong/unsafe public header: {signature}"
        );
    }
    Ok(())
}

#[test]
fn lessons_require_failed_channel_and_bounded_applicability() -> Result<()> {
    let mut feedback = Feedback {
        alignment: unknown("no judgment"),
        compilation: Evidence::Pass {
            receipt: n("checked"),
            evidence: n("compiles"),
        },
        computable: None,
        canonical: None,
    };
    assert!(failed_learning_channels(&feedback).is_empty());
    let lesson = LearningLesson {
        channel: "compilation".into(),
        mechanism: n("unresolved identifier"),
        rule: n("check helper API"),
        apply_when: n("helper is used"),
        do_not_apply_when: n("public meaning is unresolved"),
    };
    assert!(
        lesson
            .validate(&failed_learning_channels(&feedback), &[])
            .is_err()
    );
    feedback.compilation = Evidence::Fail {
        receipt: n("checked"),
        evidence: n("unresolved identifier"),
    };
    lesson.validate(&failed_learning_channels(&feedback), &[])?;
    let bundle = Bundle {
        fold: 0,
        round: 1,
        training_ids: vec!["task-secret".into()],
        prompts: Prompts {
            encoder: n("e"),
            generator: n("g"),
            decoder: n("d"),
        },
        skills: vec![],
    };
    let mut record = TrainingRecord {
        task_id: "task-secret".into(),
        candidate: Some(Candidate {
            nlfp: n("public"),
            spec: n("source"),
        }),
        feedback: Some(feedback),
        suggestion: Some(n(serde_json::to_string(&lesson)?)),
        error: None,
    };
    assert_eq!(eligible_lessons(&[record.clone()], &bundle).len(), 1);
    record.suggestion = Some(n(NO_NEW_LESSON));
    assert!(eligible_lessons(&[record.clone()], &bundle).is_empty());
    record.suggestion = Some(n("legacy ungrounded advice"));
    assert!(eligible_lessons(&[record.clone()], &bundle).is_empty());
    record.suggestion = Some(n(serde_json::to_string(&LearningLesson {
        rule: n("copy task-secret"),
        ..lesson
    })?));
    assert!(eligible_lessons(&[record], &bundle).is_empty());
    Ok(())
}

#[test]
fn compiler_learning_diagnostic_redacts_paths_and_excludes_private_judgments() {
    let feedback = Feedback {
        alignment: Evidence::Fail {
            receipt: n("private"),
            evidence: n("PRIVATE_REASON"),
        },
        compilation: Evidence::Fail {
            receipt: n("/private/receipt"),
            evidence: n("/data/run/check.lean:3:4: error: unexpected token 'in'\ninternal text"),
        },
        computable: None,
        canonical: None,
    };
    assert_eq!(
        public_compiler_learning_evidence(&feedback).as_deref(),
        Some("error: unexpected token 'in'")
    );
    let feedback = Feedback {
        compilation: unknown("compiler inconclusive"),
        ..feedback
    };
    assert!(public_compiler_learning_evidence(&feedback).is_none());
}
