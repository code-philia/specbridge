//! Offline behavior regressions for the public reviewer, not model-quality tests.
use super::*;
use std::cell::RefCell;
use std::collections::VecDeque;

// Synthetic callbacks exercise the production controller; no model efficacy claim.
#[tokio::test]
async fn linewrapped_grounding_executes_one_correction_and_rereview_or_fallback() -> Result<()> {
    let public = PublicTask::new(
        "linewrap-controller",
        "Return each input item\nin order.",
        task().signature(),
        vec![],
    )?;
    for outcome in [
        "violation",
        "pass",
        "review_error",
        "correction_error",
        "missing",
        "unresolved",
        "legacy",
    ] {
        let reviews = std::cell::Cell::new(0);
        let corrections = std::cell::Cell::new(0);
        let saved = RefCell::new(Vec::new());
        let blocked = matches!(outcome, "missing" | "unresolved" | "legacy");
        let output = bounded_semantic_review(
            n("True"),
            |source| {
                let count = reviews.get() + 1;
                reviews.set(count);
                if count == 2 && outcome == "review_error" {
                    return std::future::ready(Err(anyhow::anyhow!("synthetic re-review failure")));
                }
                let mut raw = review(if count == 2 && outcome == "pass" {
                    SemanticReviewStatus::Pass
                } else {
                    SemanticReviewStatus::Violation
                });
                if let Some(finding) = raw.findings.first_mut() {
                    finding.evidence_mode = Some(EvidenceMode::StructuralOmission);
                    match outcome {
                        "missing" => {
                            finding.repair_grounding.as_mut().unwrap().status =
                                RepairGroundingStatus::Missing
                        }
                        "unresolved" => {
                            finding.repair_grounding.as_mut().unwrap().status =
                                RepairGroundingStatus::Unresolved
                        }
                        "legacy" => finding.repair_grounding = None,
                        _ => {}
                    }
                }
                let observed = ReviewedSemantic::bind(
                    raw,
                    &semantic_review_data(&public, &n("advisory"), source.as_str(), json!({})),
                );
                assert!(observed.validation_error.is_none());
                if count == 1 {
                    assert_eq!(
                        observed.repair_route,
                        match outcome {
                            "missing" => RepairRoute::NeedsPublicClarification,
                            "unresolved" | "legacy" => RepairRoute::Unknown,
                            _ => RepairRoute::CorrectBounded,
                        }
                    );
                }
                std::future::ready(Ok(observed))
            },
            |source, retained| {
                corrections.set(corrections.get() + 1);
                assert_eq!(source.as_str(), "True");
                assert_eq!(retained.findings.len(), 1);
                assert!(retained.findings[0].machine_witness.is_none());
                assert!(retained.correction.is_none());
                std::future::ready(if outcome == "correction_error" {
                    Err(anyhow::anyhow!("synthetic correction failure"))
                } else {
                    Ok(n("(True)"))
                })
            },
            |source, observation, failure, attempted, previous| {
                saved.borrow_mut().push(json!({
                    "source":source.as_str(), "receipt":semantic_review_receipt_fields(observation),
                    "failure":failure, "attempted":attempted,
                    "previous":previous.map(NonEmpty::as_str),
                }));
                Ok(())
            },
        )
        .await?;
        let corrected = !blocked && outcome != "correction_error";
        assert_eq!(
            output.as_str(),
            if corrected { "(True)" } else { "True" },
            "{outcome}"
        );
        assert_eq!(corrections.get(), usize::from(!blocked), "{outcome}");
        assert_eq!(reviews.get(), if corrected { 2 } else { 1 }, "{outcome}");
        let records = saved.borrow();
        assert_eq!(records.len(), if blocked { 1 } else { 2 });
        assert_eq!(records[0]["attempted"], false);
        if !blocked {
            assert_eq!(records[1]["attempted"], true);
            assert_eq!(
                records[1]["previous"],
                if corrected {
                    json!("True")
                } else {
                    Value::Null
                }
            );
            assert_eq!(
                records[1]["failure"].is_string(),
                matches!(outcome, "review_error" | "correction_error")
            );
            if outcome == "violation" {
                assert_eq!(records[1]["receipt"]["repair_route"], "correct_bounded");
            }
            if outcome == "pass" {
                assert_eq!(records[1]["receipt"]["effective_status"], "pass");
            }
        }
    }
    Ok(())
}

#[test]
fn correction_representation_uses_immediate_reviewed_source() {
    let public = task();
    let nlfp = n("Return the input list.");
    let old = Candidate {
        nlfp: nlfp.clone(),
        spec: n("def problem_spec : Prop := True"),
    };
    let immediate = "def problem_spec : Prop := ∀ n : Nat, n + 1 > n";
    let review = review(SemanticReviewStatus::Violation);
    let correction = SourceCorrection::PublicReview {
        source_sha256: "test-only",
        source: immediate,
        instruction: PUBLIC_FINDINGS_CORRECTION_INSTRUCTION,
        review: &review,
    };
    let selected = reviewed_source(
        Some((
            &old,
            &Feedback {
                compilation: unknown("not compiler evidence"),
                computable: None,
                alignment: unknown("private judgment excluded"),
                canonical: None,
            },
        )),
        Some(&correction),
    );
    assert_eq!(selected, immediate);
    assert_eq!(
        representation_review(public.natural_language(), nlfp.as_str(), selected),
        representation_review(public.natural_language(), nlfp.as_str(), immediate)
    );
    assert_ne!(
        representation_review(public.natural_language(), nlfp.as_str(), selected),
        representation_review(public.natural_language(), nlfp.as_str(), "")
    );
    assert_eq!(reviewed_source(None, None), "");
}

fn task() -> PublicTask {
    PublicTask::new(
        "synthetic-public",
        "Return each input item in order.",
        "def implementation (xs : List Nat) : List Nat",
        vec![],
    )
    .unwrap()
}
fn review(status: SemanticReviewStatus) -> SemanticReview {
    SemanticReview {
        status,
        findings: if status == SemanticReviewStatus::Violation {
            vec![SemanticFinding {
                kind: SemanticFindingKind::VacuousTautology,
                public_basis: "Return each input item in order.".into(),
                source_evidence: "True".into(),
                explanation: "The result is unconstrained even on a nonempty input.".into(),
                repair_grounding: Some(RepairGrounding {
                    status: RepairGroundingStatus::Determined,
                    public_basis: "Return each input item in order.".into(),
                    semantic_delta: "Relate the returned list to the input list in order.".into(),
                    rationale:
                        "The public sentence specifies the complete list relation (model judgment)."
                            .into(),
                }),
                evidence_mode: None,
                witness: None,
                machine_witness: None,
            }]
        } else {
            vec![]
        },
        uncertainty: (status == SemanticReviewStatus::Unknown)
            .then(|| "The public wording leaves a required convention unresolved.".into()),
        correction: (status == SemanticReviewStatus::Violation)
            .then(|| "Relate the result to the input items in order.".into()),
    }
}

fn observed_review(status: SemanticReviewStatus) -> ReviewedSemantic {
    ReviewedSemantic::bind(
        review(status),
        &semantic_review_data(&task(), &n("Return the input list."), "True", json!({})),
    )
}

#[tokio::test]
async fn loopback_real_llm_review_boundaries_have_expected_http_counts() -> Result<()> {
    const CHILD: &str = "NLSPEC_REVIEW_LOOPBACK_CHILD";
    if std::env::var_os(CHILD).is_some() {
        return review_loopback_child().await;
    }
    use std::sync::Mutex;
    use tokio::{
        io::{AsyncReadExt, AsyncWriteExt},
        net::TcpListener,
    };
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let endpoint = format!("http://{}/v1", listener.local_addr()?);
    let requests = std::sync::Arc::new(Mutex::new(Vec::<Value>::new()));
    let observed = requests.clone();
    let worker = tokio::spawn(async move {
        while let Ok((mut socket, _)) = listener.accept().await {
            let mut bytes = Vec::new();
            let mut buffer = [0; 8192];
            let (header_end, length) = loop {
                let size = socket.read(&mut buffer).await.unwrap();
                if size == 0 {
                    return;
                }
                bytes.extend_from_slice(&buffer[..size]);
                if let Some(at) = bytes.windows(4).position(|s| s == b"\r\n\r\n") {
                    let header = String::from_utf8_lossy(&bytes[..at]);
                    let length = header
                        .lines()
                        .find_map(|line| {
                            line.to_ascii_lowercase()
                                .strip_prefix("content-length:")
                                .map(|value| value.trim().parse::<usize>().unwrap())
                        })
                        .unwrap();
                    break (at + 4, length);
                }
            };
            while bytes.len() < header_end + length {
                let size = socket.read(&mut buffer).await.unwrap();
                if size == 0 {
                    return;
                }
                bytes.extend_from_slice(&buffer[..size]);
            }
            let request: Value =
                serde_json::from_slice(&bytes[header_end..header_end + length]).unwrap();
            let input: Value =
                serde_json::from_str(request["messages"][1]["content"].as_str().unwrap()).unwrap();
            let case = input["case"].as_str().unwrap().to_owned();
            observed.lock().unwrap().push(input);
            let content = match case.as_str() {
                "unbound" => serde_json::to_string(&json!({
                    "status":"violation", "findings":[{"kind":"vacuous_tautology","public_basis":"invented obligation","source_evidence":"True","explanation":"retained raw finding"}], "correction":null, "uncertainty":null
                })).unwrap(),
                "missing_correction" => serde_json::to_string(&json!({
                    "status":"violation", "findings":[{"kind":"vacuous_tautology","public_basis":"Return each input item in order.","source_evidence":"True","explanation":"supported finding","repair_grounding":{"status":"determined","public_basis":"Return each input item in order.","semantic_delta":"Connect output to input in order.","rationale":"Public wording determines the identity list relation (model judgment)."}}], "correction":null, "uncertainty":null
                })).unwrap(),
                "legacy_grounding" | "missing_grounding" | "unresolved_grounding" | "invalid_mode" => {
                    let mut value = serde_json::to_value(review(SemanticReviewStatus::Violation)).unwrap();
                    let finding = &mut value["findings"][0];
                    match case.as_str() {
                        "legacy_grounding" => { finding.as_object_mut().unwrap().remove("repair_grounding"); }
                        "missing_grounding" => finding["repair_grounding"]["status"] = json!("missing"),
                        "unresolved_grounding" => finding["repair_grounding"]["status"] = json!("unresolved"),
                        "invalid_mode" => {
                            finding["kind"] = json!("concrete_public_violation");
                            finding["evidence_mode"] = json!("structural_omission");
                        }
                        _ => unreachable!(),
                    }
                    serde_json::to_string(&value).unwrap()
                }
                "correction" => {
                    assert_eq!(request["messages"][0]["content"], "correct");
                    serde_json::to_string(&json!({"source":"True"})).unwrap()
                }
                "malformed_core" => "{\"status\":\"violation\",\"findings\":[]}".into(),
                _ => panic!("unexpected review loopback case {case}"),
            };
            let body = json!({"model":"offline-fixture","choices":[{"message":{"content":format!("```json\n{content}\n```")}}],"usage":{"prompt_tokens":1,"completion_tokens":1}}).to_string();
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
    let root = std::env::temp_dir().join(format!("nlspec-review-loopback-{}", std::process::id()));
    let mut command = tokio::process::Command::new(std::env::current_exe()?);
    command.args(["--exact", "bridge::bridge::review_tests::loopback_real_llm_review_boundaries_have_expected_http_counts", "--nocapture"])
        .env_clear().env(CHILD, &root).env("OPENAI_BASE", endpoint).env("OPENAI_KEY", "offline-fixture-not-a-secret").kill_on_drop(true);
    let result = tokio::time::timeout(std::time::Duration::from_secs(30), command.output()).await?;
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
        12,
        "one unbound + two bound + one correction + four grounding/mode stops + four malformed-core requests"
    );
    assert_eq!(
        requests.iter().filter(|r| r["case"] == "unbound").count(),
        1
    );
    assert_eq!(
        requests
            .iter()
            .filter(|r| r["case"] == "missing_correction")
            .count(),
        2
    );
    assert_eq!(
        requests
            .iter()
            .filter(|r| r["case"] == "correction")
            .count(),
        1
    );
    assert_eq!(
        requests
            .iter()
            .filter(|r| r["case"] == "malformed_core")
            .count(),
        4
    );
    for case in [
        "legacy_grounding",
        "missing_grounding",
        "unresolved_grounding",
        "invalid_mode",
    ] {
        assert_eq!(requests.iter().filter(|r| r["case"] == case).count(), 1);
    }
    std::fs::remove_dir_all(root).ok();
    Ok(())
}

async fn review_loopback_child() -> Result<()> {
    use crate::runtime::{circuit::Circuit, llm::LlmClient};
    let root = std::path::PathBuf::from(std::env::var_os("NLSPEC_REVIEW_LOOPBACK_CHILD").unwrap());
    let repo = root.join("repository");
    let output = root.join("output");
    tokio::fs::create_dir_all(&repo).await?;
    tokio::fs::create_dir_all(&output).await?;
    let circuit = Circuit::open(&repo, Default::default()).await?;
    let llm = LlmClient::from_environment_with_limit(&repo, &output, "offline-fixture", circuit, 1)
        .await?;
    let data = semantic_review_data(&task(), &n("Public interpretation"), "True", json!({}));
    let review = |case: &'static str| {
        let llm = llm.clone();
        let request = json!({"case":case,"input":data.clone()});
        async move {
            llm.json_validated::<SemanticReview, _>(
                "public_semantic_reviewer",
                "review",
                &request,
                |value| value.validate(),
            )
            .await
        }
    };
    let unbound = review("unbound").await?;
    let observed = ReviewedSemantic::bind(unbound, &data);
    assert_eq!(observed.review.findings.len(), 1);
    assert_eq!(observed.effective_status, SemanticReviewStatus::Unknown);
    assert_eq!(
        observed.correction_status,
        ReviewCorrectionStatus::ContextUnbound
    );
    let saved = RefCell::new(Vec::new());
    let correction_llm = &llm;
    let corrected = bounded_semantic_review(
        n("True"),
        |_| finish_semantic_review(&data, review("missing_correction")),
        |source, finding| async move {
            assert_eq!(
                finding.correction_instruction(),
                PUBLIC_FINDINGS_CORRECTION_INSTRUCTION
            );
            let response: Value = correction_llm
                .json_validated(
                    "semantic_correction",
                    "correct",
                    &json!({"case":"correction", "public_task":task(), "previous_source":source,
                    "review":finding, "instruction":finding.correction_instruction()}),
                    |value: &Value| {
                        ensure!(
                            value["source"].as_str().is_some_and(|s| !s.is_empty()),
                            "missing source"
                        );
                        Ok(())
                    },
                )
                .await?;
            NonEmpty::new(response["source"].as_str().unwrap())
        },
        |_, observation, failure, attempted, previous| {
            assert!(failure.is_none());
            assert_eq!(attempted, previous.is_some());
            saved
                .borrow_mut()
                .push(semantic_review_receipt_fields(observation));
            Ok(())
        },
    )
    .await?;
    assert_eq!(corrected.as_str(), "True");
    let saved = saved.into_inner();
    assert_eq!(saved.len(), 2);
    for observation in saved.iter() {
        assert_eq!(observation["effective_status"], "violation");
        assert_eq!(observation["correction_status"], "missing_correction");
        assert!(observation["review"]["correction"].is_null());
        assert_eq!(
            observation["review"]["findings"][0]["explanation"],
            "supported finding"
        );
    }
    for (case, route) in [
        ("legacy_grounding", RepairRoute::Unknown),
        ("missing_grounding", RepairRoute::NeedsPublicClarification),
        ("unresolved_grounding", RepairRoute::Unknown),
        ("invalid_mode", RepairRoute::Unknown),
    ] {
        let observation = ReviewedSemantic::bind(review(case).await?, &data);
        assert_eq!(observation.repair_route, route);
        assert_eq!(observation.effective_status, SemanticReviewStatus::Unknown);
        let unchanged = bounded_semantic_review(
            n("True"),
            |_| std::future::ready(Ok(observation.clone())),
            |_, _| async { panic!("grounding/mode stop must not call correction") },
            |_, _, _, attempted, _| {
                assert!(!attempted);
                Ok(())
            },
        )
        .await?;
        assert_eq!(unchanged.as_str(), "True");
    }
    assert!(review("malformed_core").await.is_err());
    Ok(())
}

#[test]
fn review_requires_actual_public_basis_and_source_evidence() {
    let data = semantic_review_data(
        &task(),
        &n("Return the input list."),
        "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := True",
        json!({}),
    );
    let mut r = review(SemanticReviewStatus::Violation);
    r.findings[0].public_basis = "The output must be sorted.".into();
    assert!(
        r.validate_context(&data).is_err(),
        "invented obligation cannot authorize correction"
    );
    r.findings[0].public_basis = "Return each input item in order.".into();
    r.findings[0].source_evidence = "f xs = []".into();
    assert!(
        r.validate_context(&data).is_err(),
        "invented source is not evidence"
    );
}

#[test]
fn comments_do_not_supply_source_evidence_and_logical_forms_are_not_banned() {
    let data = semantic_review_data(
        &task(),
        &n("public interpretation"),
        "-- True\ndef problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := f xs = xs",
        json!({}),
    );
    assert!(
        review(SemanticReviewStatus::Violation)
            .validate_context(&data)
            .is_err()
    );
    for source in [
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True",
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := ∃ y, f x = y ∧ y = x",
    ] {
        validate_spec_source(source).unwrap();
        let d = semantic_review_data(&task(), &n("public interpretation"), source, json!({}));
        review(SemanticReviewStatus::Pass)
            .validate_context(&d)
            .unwrap();
    }
}

#[test]
fn uncertainty_and_contradictory_review_states_are_distinct() {
    review(SemanticReviewStatus::Unknown).validate().unwrap();
    let mut unexplained = review(SemanticReviewStatus::Unknown);
    unexplained.uncertainty = None;
    assert!(
        unexplained.validate().is_err(),
        "uncertainty requires a visible reason"
    );
    let mut r = review(SemanticReviewStatus::Violation);
    r.status = SemanticReviewStatus::Pass;
    assert!(r.validate().is_err());
    r.status = SemanticReviewStatus::Unknown;
    assert!(r.validate().is_err(), "UNKNOWN cannot authorize correction");
    let mut r = review(SemanticReviewStatus::Violation);
    r.findings.clear();
    assert!(r.validate().is_err());
}

#[test]
fn reviewer_payload_has_only_public_inputs_not_learned_or_reference_evidence() {
    let payload = semantic_review_data(
        &task(),
        &n("public interpretation"),
        "candidate",
        json!({"module":"public support"}),
    );
    let keys: BTreeSet<_> = payload
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    assert_eq!(
        keys,
        BTreeSet::from([
            "public_task",
            "nlfp",
            "candidate_source",
            "permitted_public_support",
            "artifact_contract",
            "method_budget"
        ])
    );
    let wire = serde_json::to_string(&payload).unwrap();
    for forbidden in [
        "training_reference",
        "alignment",
        "feedback",
        "skills",
        "reference_specification",
    ] {
        assert!(!wire.contains(forbidden));
    }
}

#[test]
fn learned_guidance_rejects_ids_at_punctuation_and_private_paths_but_allows_public_apis() {
    let ids = vec!["synthetic_41".to_owned()];
    for text in [
        "For synthetic_41, use this answer",
        "See synthetic_41.",
        "(synthetic_41)",
        "physical-calls/trace.json",
        "runs/case/result.json",
        "PRIVATE_REFERENCE",
    ] {
        assert!(validate_learned_text(text, &ids).is_err(), "{text}");
    }
    for text in [
        "Preserve guard scope.",
        "Use Mathlib/Data/List/Basic.lean APIs.",
        "synthetic_410 is another identifier",
        "synthetic_41_extra is another identifier",
    ] {
        validate_learned_text(text, &ids).unwrap();
    }
}

#[tokio::test]
async fn pass_unknown_and_review_failure_preserve_core_without_correction() {
    for status in [
        Some(SemanticReviewStatus::Pass),
        Some(SemanticReviewStatus::Unknown),
        None,
    ] {
        let saved = RefCell::new(vec![]);
        let output = bounded_semantic_review(
            n("original safe source"),
            |_| async move {
                status
                    .map(observed_review)
                    .ok_or_else(|| anyhow::anyhow!("offline reviewer unavailable"))
            },
            |_, _| async { panic!("no correction allowed without a public violation") },
            |source, r, failure, attempted, previous| {
                saved.borrow_mut().push((
                    source.clone(),
                    r.map(|r| r.review.status),
                    failure,
                    attempted,
                    previous.cloned(),
                ));
                Ok(())
            },
        )
        .await
        .unwrap();
        assert_eq!(output.as_str(), "original safe source");
        let records = saved.borrow();
        assert_eq!(records.len(), 1);
        assert!(!records[0].3);
        assert_eq!(records[0].1, status);
        assert_eq!(records[0].2.is_some(), status.is_none());
    }
}

#[tokio::test]
async fn persistent_violation_stops_after_one_correction_and_keeps_both_reviews() {
    let reviewed = RefCell::new(vec![]);
    let saved = RefCell::new(vec![]);
    let corrected = RefCell::new(0);
    let result = bounded_semantic_review(
        n("initial"),
        |source| {
            reviewed.borrow_mut().push(source);
            async { Ok(observed_review(SemanticReviewStatus::Violation)) }
        },
        |source, _| {
            assert_eq!(source.as_str(), "initial");
            *corrected.borrow_mut() += 1;
            async { Ok(n("corrected but still flawed")) }
        },
        |source, r, failure, attempted, previous| {
            saved.borrow_mut().push((
                source.clone(),
                r.unwrap().review.status,
                failure,
                attempted,
                previous.cloned(),
            ));
            Ok(())
        },
    )
    .await
    .unwrap();
    assert_eq!(*corrected.borrow(), 1);
    assert_eq!(reviewed.borrow().len(), 2);
    assert_eq!(result.as_str(), "corrected but still flawed");
    let records = saved.borrow();
    assert_eq!(records.len(), 2);
    assert_eq!(
        records[1].1,
        SemanticReviewStatus::Violation,
        "remaining violation must not become a pass"
    );
    assert_eq!(records[1].4.as_ref().unwrap().as_str(), "initial");
}

#[tokio::test]
async fn correction_and_rereview_errors_preserve_sources_and_uncertainty() {
    for correction_fails in [true, false] {
        let reviews = RefCell::new(VecDeque::from([
            Ok(observed_review(SemanticReviewStatus::Violation)),
            Err(anyhow::anyhow!("offline re-review failure")),
        ]));
        let saved = RefCell::new(vec![]);
        let result = bounded_semantic_review(
            n("original"),
            |_| {
                let value = reviews.borrow_mut().pop_front().unwrap();
                async { value }
            },
            |_, _| async move {
                if correction_fails {
                    anyhow::bail!("offline correction failure")
                }
                Ok(n("new source"))
            },
            |source, r, failure, attempted, previous| {
                saved.borrow_mut().push((
                    source.clone(),
                    r.map(|r| r.review.status),
                    failure,
                    attempted,
                    previous.cloned(),
                ));
                Ok(())
            },
        )
        .await
        .unwrap();
        assert_eq!(
            result.as_str(),
            if correction_fails {
                "original"
            } else {
                "new source"
            }
        );
        let records = saved.borrow();
        assert_eq!(records.len(), 2);
        assert!(records[1].2.is_some());
        assert!(records[1].3);
        if !correction_fails {
            assert_eq!(records[1].1, None);
        }
    }
}

#[tokio::test]
async fn no_op_correction_keeps_two_distinct_observations() {
    let count = RefCell::new(0);
    let saved = RefCell::new(vec![]);
    bounded_semantic_review(n("same source"), |_| {
        *count.borrow_mut()+=1;
        let status=if *count.borrow()==1 {SemanticReviewStatus::Violation} else {SemanticReviewStatus::Unknown};
        async move {Ok(observed_review(status))}
    }, |source,_| async {Ok(source)}, |source,r,failure,attempted,previous| {
        saved.borrow_mut().push(json!({"source":source,"status":r.map(|r|r.review.status),"failure":failure,"attempted":attempted,"previous":previous}));Ok(())
    }).await.unwrap();
    let observations = saved.borrow();
    assert_eq!(observations.len(), 2);
    assert_ne!(
        json_sha256(&observations[0]).unwrap(),
        json_sha256(&observations[1]).unwrap()
    );
}

// A local format-recovery harness using the same core validator as review_source.
// It counts validator attempts, not real HTTP calls or transport retries.
async fn offline_review_request(raw: Value, attempts: &RefCell<usize>) -> Result<SemanticReview> {
    for _ in 0..4 {
        *attempts.borrow_mut() += 1;
        let parsed: SemanticReview = serde_json::from_value(raw.clone())?;
        if parsed.validate().is_ok() {
            return Ok(parsed);
        }
    }
    anyhow::bail!("offline format recovery exhausted")
}

#[tokio::test]
async fn unbound_findings_keep_original_receipt_and_never_retry_or_correct() {
    for public_unbound in [true, false] {
        let mut original = review(SemanticReviewStatus::Violation);
        if public_unbound {
            original.findings[0].public_basis = "An invented public obligation.".into();
        } else {
            original.findings[0].source_evidence = "f xs = []".into();
        }
        let raw = serde_json::to_value(&original).unwrap();
        let data = semantic_review_data(&task(), &n("Public interpretation"), "True", json!({}));
        let attempts = RefCell::new(0);
        let reviews = RefCell::new(0);
        let saved = RefCell::new(vec![]);
        let output = bounded_semantic_review(
            n("True"),
            |_| {
                *reviews.borrow_mut() += 1;
                finish_semantic_review(&data, offline_review_request(raw.clone(), &attempts))
            },
            |_, _| async { panic!("unbound evidence cannot authorize correction") },
            |_, r, failure, attempted, previous| {
                assert!(failure.is_none());
                assert!(!attempted);
                assert!(previous.is_none());
                saved.borrow_mut().push(semantic_review_receipt_fields(r));
                Ok(())
            },
        )
        .await
        .unwrap();
        assert_eq!(output.as_str(), "True");
        assert_eq!(*reviews.borrow(), 1);
        assert_eq!(*attempts.borrow(), 1);
        let records = saved.borrow();
        assert_eq!(records.len(), 1);
        let receipt = &records[0];
        assert_eq!(
            receipt["review"], raw,
            "all original finding and correction bytes survive"
        );
        assert_eq!(receipt["original_status"], "violation");
        assert_eq!(receipt["status"], "unknown");
        assert_eq!(receipt["effective_status"], "unknown");
        assert_eq!(receipt["correction_status"], "context_unbound");
        assert!(
            receipt["validation_error"]
                .as_str()
                .unwrap()
                .contains(if public_unbound {
                    "exact public basis"
                } else {
                    "non-comment source evidence"
                })
        );
        let work = std::env::temp_dir().join(format!(
            "nlspec-unbound-review-{}-{}-{}",
            std::process::id(),
            crate::runtime::circuit::now_ms(),
            public_unbound,
        ));
        let path = persist_semantic_review_receipt(&work, receipt).unwrap();
        let persisted: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        assert_eq!(persisted["review"], raw);
        assert_eq!(persisted["validation_error"], receipt["validation_error"]);
        std::fs::remove_dir_all(work).unwrap();
    }
}

#[tokio::test]
async fn missing_correction_attempts_one_correction_and_rereview_without_format_retry() {
    // Optional instructions may be omitted, null, empty, or whitespace.
    for instruction in [None, Some(Value::Null), Some(json!("")), Some(json!("  "))] {
        let mut raw = serde_json::to_value(review(SemanticReviewStatus::Violation)).unwrap();
        raw.as_object_mut().unwrap().remove("correction");
        if let Some(value) = instruction {
            raw["correction"] = value;
        }
        let original: SemanticReview = serde_json::from_value(raw.clone()).unwrap();
        let data = semantic_review_data(&task(), &n("Public interpretation"), "True", json!({}));
        let attempts = RefCell::new(0);
        let reviews = RefCell::new(0);
        let saved = RefCell::new(vec![]);
        let corrections = RefCell::new(0);
        let output = bounded_semantic_review(
            n("True"),
            |_| {
                *reviews.borrow_mut() += 1;
                finish_semantic_review(&data, offline_review_request(raw.clone(), &attempts))
            },
            |source, finding| {
                *corrections.borrow_mut() += 1;
                assert_eq!(source.as_str(), "True");
                assert_eq!(finding, actionable_review(&original));
                assert_eq!(
                    finding.correction_instruction(),
                    PUBLIC_FINDINGS_CORRECTION_INSTRUCTION
                );
                // A no-op response must still leave the remaining violation explicit.
                async { Ok(source) }
            },
            |_, r, failure, attempted, previous| {
                assert!(failure.is_none());
                assert_eq!(attempted, !saved.borrow().is_empty());
                assert_eq!(previous.map(NonEmpty::as_str), attempted.then_some("True"));
                saved.borrow_mut().push(semantic_review_receipt_fields(r));
                Ok(())
            },
        )
        .await
        .unwrap();
        assert_eq!(output.as_str(), "True");
        assert_eq!(*corrections.borrow(), 1);
        assert_eq!(*reviews.borrow(), 2);
        assert_eq!(
            *attempts.borrow(),
            2,
            "one request per review, no format retry"
        );
        let records = saved.borrow();
        assert_eq!(records.len(), 2);
        assert_eq!(records[1]["effective_status"], "violation");
        assert_eq!(records[1]["review"]["findings"], raw["findings"]);
        let receipt = &records[0];
        assert_eq!(receipt["review"], serde_json::to_value(original).unwrap());
        assert_eq!(receipt["review"]["findings"], raw["findings"]);
        assert_eq!(receipt["original_status"], "violation");
        assert_eq!(receipt["status"], "violation");
        assert_eq!(receipt["effective_status"], "violation");
        assert_eq!(receipt["correction_status"], "missing_correction");
        assert!(receipt["validation_error"].is_null());
    }
}

#[test]
fn repeated_sources_keep_distinct_review_receipts_and_detect_tampering() {
    let work = std::env::temp_dir().join(format!(
        "nlspec-review-receipts-{}-{}",
        std::process::id(),
        crate::runtime::circuit::now_ms()
    ));
    let first =
        json!({"source_sha256":"same-source","status":"violation","correction_attempted":false});
    let second =
        json!({"source_sha256":"same-source","status":"unknown","correction_attempted":true});
    let a = persist_semantic_review_receipt(&work, &first).unwrap();
    let b = persist_semantic_review_receipt(&work, &second).unwrap();
    assert_ne!(a, b);
    assert_eq!(persist_semantic_review_receipt(&work, &first).unwrap(), a);
    assert_eq!(
        serde_json::from_slice::<Value>(&std::fs::read(&a).unwrap()).unwrap(),
        first
    );
    assert_eq!(
        std::fs::read_dir(work.join("public-semantic-review"))
            .unwrap()
            .count(),
        2
    );
    std::fs::write(&a, b"{}").unwrap();
    assert!(persist_semantic_review_receipt(&work, &first).is_err());
    std::fs::remove_dir_all(work).unwrap();
}

#[test]
fn public_prose_binding_allows_only_presentation_whitespace() {
    assert!(public_prose_excerpt_matches(
        "Retain every input item;\npreserve their order.",
        "Retain every input item; preserve their order."
    ));
    assert!(public_prose_excerpt_matches(
        "Return\r\n  the value.",
        "Return the value."
    ));
    assert!(public_prose_excerpt_matches(
        "Find the longest palindromic suffix,\n then reverse the preceding portion. Example: \"cat\".",
        "Find the longest palindromic suffix, then reverse the preceding portion."
    ));
    for excerpt in [
        "",
        "Return value.",
        "return the value.",
        "Return the value!",
        "Return the  other value.",
    ] {
        assert!(
            !public_prose_excerpt_matches("Return\n the value.", excerpt),
            "{excerpt:?}"
        );
    }
    for (public, excerpt) in [
        ("Return \"a  b\" exactly.", "Return \"a b\" exactly."),
        ("Return 'a  b' exactly.", "Return 'a b' exactly."),
        ("Return `a  b` exactly.", "Return `a b` exactly."),
        ("Return \"a  b\" exactly.", "a b"),
        ("Return a\nb.", "Return ab."),
    ] {
        assert!(!public_prose_excerpt_matches(public, excerpt));
    }
    assert!(public_prose_excerpt_matches(
        "Return \"a  b\" exactly.",
        "\"a  b\""
    ));
}

#[test]
fn linewrapped_public_findings_bind_without_weakening_source_or_signature_checks() {
    let task = PublicTask::new(
        "synthetic-linewrap",
        "Return each input item\nin order.",
        "def implementation (xs : List Nat) : List Nat",
        vec![],
    )
    .unwrap();
    let source = "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := True";
    let data = semantic_review_data(&task, &n("public interpretation"), source, json!({}));
    let mut finding = review(SemanticReviewStatus::Violation);
    finding.findings[0].public_basis = "Return each input item in order.".into();
    finding.findings[0]
        .repair_grounding
        .as_mut()
        .unwrap()
        .public_basis = task.natural_language().into();
    finding.validate_context(&data).unwrap();
    finding.findings[0].source_evidence = "f xs = []".into();
    assert!(finding.validate_context(&data).is_err());
    finding.findings[0].source_evidence = "True".into();
    finding.findings[0].public_basis = "Return each item in order.".into();
    assert!(finding.validate_context(&data).is_err());
}

#[test]
fn grounding_and_finding_share_only_conservative_natural_language_binding() {
    let source = "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := True";
    for (public, citation, accepted) in [
        (
            "Return each input item\nin order.",
            "Return each input item in order.",
            true,
        ),
        ("Return\r\n  the value.", "Return the value.", true),
        (
            "Return each input item\nin order.",
            "Return each item in order.",
            false,
        ),
        ("Return the value.", "return the value.", false),
        ("Return n <= 3.", "Return n < 3.", false),
        ("Return 10 items.", "Return 11 items.", false),
        ("Return \"a  b\" exactly.", "\"a  b\"", true),
        ("Return \"a  b\" exactly.", "Return \"a b\" exactly.", false),
        ("Return 'a  b' exactly.", "Return 'a b' exactly.", false),
        ("Return `a  b` exactly.", "Return `a b` exactly.", false),
        ("Return \"x\"\nin order.", "Return \"x\" in order.", false),
        ("Return a\nb.", "Return ab.", false),
        ("Return the value.", "Use an unsupported mapping.", false),
    ] {
        let public_task =
            PublicTask::new("public-grounding", public, task().signature(), vec![]).unwrap();
        // Even an exact advisory NLFP quote cannot authorize a repair.
        let data = semantic_review_data(&public_task, &n(citation), source, json!({}));
        for grounding in [false, true] {
            let mut r = review(SemanticReviewStatus::Violation);
            r.findings[0].public_basis = public.into();
            r.findings[0]
                .repair_grounding
                .as_mut()
                .unwrap()
                .public_basis = public.into();
            if grounding {
                r.findings[0]
                    .repair_grounding
                    .as_mut()
                    .unwrap()
                    .public_basis = citation.into();
            } else {
                r.findings[0].public_basis = citation.into();
            }
            assert_eq!(
                r.validate_context(&data).is_ok(),
                accepted,
                "grounding={grounding}, public={public:?}, citation={citation:?}"
            );
        }
    }
}

#[test]
fn grounding_keeps_signature_support_bounds_and_existing_source_checks() {
    let public = task();
    let source = "def problem_spec (f : List Nat → List Nat) (xs : List Nat) : Prop := True";
    let data = semantic_review_data(
        &public,
        &n("Advisory only."),
        source,
        json!({"nested": ["def helper\n  (n : Nat) : Nat := n", "literal <= 7"]}),
    );
    for (citation, accepted) in [
        (public.signature(), true),
        ("def implementation (xs : List Nat) :\n List Nat", false),
        ("def helper\n  (n : Nat) : Nat := n", true),
        ("def helper (n : Nat) : Nat := n", false),
        ("literal < 7", false),
        ("Advisory only.", false),
        ("", false),
    ] {
        let mut r = review(SemanticReviewStatus::Violation);
        r.findings[0]
            .repair_grounding
            .as_mut()
            .unwrap()
            .public_basis = citation.into();
        assert_eq!(r.validate_context(&data).is_ok(), accepted, "{citation:?}");
    }
    let mut r = review(SemanticReviewStatus::Violation);
    r.findings[0].source_evidence = "Prop := False".into();
    assert!(r.validate_context(&data).is_err());
    r.findings[0].source_evidence = "True".into();
    r.findings[0]
        .repair_grounding
        .as_mut()
        .unwrap()
        .semantic_delta
        .clear();
    assert!(r.validate_context(&data).is_err());

    let literal_source = "def label : String := \"a  b\"\ndef problem_spec : Prop := True";
    let literal_data = semantic_review_data(&public, &n("advisory"), literal_source, json!({}));
    for (evidence, accepted) in [
        ("\"a  b\"", true),
        ("\"a b\"", false),
        ("Prop := False", false),
    ] {
        let mut r = review(SemanticReviewStatus::Violation);
        r.findings[0].source_evidence = evidence.into();
        assert_eq!(
            r.validate_context(&literal_data).is_ok(),
            accepted,
            "{evidence:?}"
        );
    }
}
