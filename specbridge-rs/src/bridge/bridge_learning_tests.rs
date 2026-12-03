use super::*;

fn fixture() -> Result<(PublicTask, Candidate, Feedback)> {
    let task = PublicTask::new(
        "public-test-id",
        "Return the input unchanged.",
        "def implementation (x : Nat) : Nat",
        vec![],
    )?;
    let candidate = Candidate {
        nlfp: n("increment"),
        spec: n("def problem_spec (f : Nat → Nat) (x : Nat) : Prop := f x = x + 1"),
    };
    let point = Point {
        arguments: vec![json!(0)],
        output: json!(0),
    };
    let checked = CheckedTrainingPoint::new(
        LearningBinding::new(&task, &candidate)?,
        point.clone(),
        true,
        false,
        true,
    )?;
    let row = json!({"point":point,"expected":true,"proved":false,"training_point":checked,
        "candidate_point_audit":"/tmp/candidate-secret.json","reference":{"point_audit":"/tmp/reference-secret.json"}});
    let feedback = Feedback {
        alignment: Evidence::Fail {
            receipt: n("private-alignment-receipt"),
            evidence: n("private-alignment-rationale"),
        },
        compilation: unknown("not checked"),
        computable: Some(Evidence::Fail {
            receipt: n(
                json!({"disagreements":[row, row],"errors":["private-case-error"]}).to_string(),
            ),
            evidence: n("private-training-rationale"),
        }),
        canonical: Some(Evidence::Fail {
            receipt: n("private-canonical-receipt"),
            evidence: n("private-canonical-rationale"),
        }),
    };
    Ok((task, candidate, feedback))
}

fn grounding(truth: Option<bool>, basis: Option<&str>) -> GroundingResponse {
    GroundingResponse {
        rows: vec![GroundingRow {
            index: 0,
            truth,
            public_basis: basis.map(str::to_owned),
            derivation: truth.map(|_| "At input zero, the output zero is unchanged.".to_owned()),
        }],
    }
}

#[test]
fn grounding_and_learning_payloads_allow_only_public_evidence() -> Result<()> {
    let (task, candidate, feedback) = fixture()?;
    let points = checked_training_points(&task, &candidate, &feedback)?;
    assert_eq!(points.len(), 1, "duplicate points are collapsed");
    let request = grounding_request(&task, &points, "test contract");
    assert_eq!(
        request["points"],
        json!([{"index":0,"point":{"arguments":[0],"output":0}}])
    );
    let text = request.to_string();
    assert!(!text.contains("increment") && !text.contains("problem_spec"));
    for marker in ["expected_truth", "candidate_truth", "reference", "/tmp/"] {
        assert!(!text.contains(marker));
    }
    let ground = grounding(Some(true), Some("Return the input unchanged."));
    ground.validate(&task, points.len())?;
    let admitted = admit_counterexamples(points, ground);
    let request = learning_request(
        Phase::Library,
        &task,
        &candidate,
        &feedback,
        &["alignment", "computable", "canonical"],
        &admitted,
        "test contract",
    );
    assert_eq!(
        request["public_counterexamples"],
        json!([{
            "point":{"arguments":[0],"output":0},"public_expected_truth":true,
            "candidate_proposition_truth":false,"candidate_check":"lean_native_decide",
            "public_basis":"Return the input unchanged.",
            "public_derivation":"At input zero, the output zero is unchanged.",
            "public_authority":"public_model_judgment"
        }])
    );
    for marker in [
        "private-",
        "reference-secret",
        "candidate-secret",
        "point_audit",
        "sha256",
        "/tmp/",
    ] {
        assert!(!request.to_string().contains(marker), "leaked {marker}");
    }
    Ok(())
}

#[test]
fn stale_unverified_or_disputed_points_cannot_enter_learning() -> Result<()> {
    let (task, candidate, mut feedback) = fixture()?;
    for stale in [
        Candidate {
            spec: n("changed source"),
            ..candidate.clone()
        },
        Candidate {
            nlfp: n("changed interpretation"),
            ..candidate.clone()
        },
    ] {
        assert!(checked_training_points(&task, &stale, &feedback)?.is_empty());
    }
    let changed_task =
        PublicTask::new(task.id(), "Return the increment.", task.signature(), vec![])?;
    assert!(checked_training_points(&changed_task, &candidate, &feedback)?.is_empty());
    for ground in [
        grounding(None, None),
        grounding(Some(false), Some("Return the input unchanged.")),
    ] {
        let points = checked_training_points(&task, &candidate, &feedback)?;
        ground.validate(&task, points.len())?;
        assert!(admit_counterexamples(points, ground).is_empty());
    }
    for basis in ["", "invented public wording"] {
        assert!(
            grounding(Some(true), Some(basis))
                .validate(&task, 1)
                .is_err()
        );
    }
    let Some(Evidence::Fail { receipt, .. }) = &feedback.computable else {
        unreachable!()
    };
    let mut transcript: Value = serde_json::from_str(receipt.as_str())?;
    let original = transcript["disagreements"][0].clone();
    for (key, replacement) in [
        ("candidate_point_audit", Value::Null),
        ("reference", Value::Null),
        ("training_point", Value::Null),
        ("proved", json!(true)),
        ("point", json!({"arguments":[0],"output":1})),
    ] {
        let mut row = original.clone();
        row[key] = replacement;
        transcript["disagreements"] = json!([row]);
        feedback.computable = Some(Evidence::Fail {
            receipt: n(transcript.to_string()),
            evidence: n("test failure"),
        });
        assert!(
            checked_training_points(&task, &candidate, &feedback)?.is_empty(),
            "accepted {key}"
        );
    }
    feedback.computable = Some(unknown("timeout"));
    assert!(checked_training_points(&task, &candidate, &feedback)?.is_empty());
    Ok(())
}
