//! Local persistence tests only. Closures exercise checkpoint infrastructure;
//! production StagewiseAdapter always owns and delegates to real BridgeAdapter.
use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};

struct LocalRoot(PathBuf);
impl LocalRoot {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "bridge-stagewise-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::SeqCst)
        ));
        fs::create_dir(&root).unwrap();
        Self(root)
    }
    fn child(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for LocalRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn input(role: &str, args: Value) -> Value {
    public_input(
        &json!({"role":role,"scope":{"config":{"adapter_revision":"v28","model":"real-model","budgets":{"limit":1},"dataset":"two-tasks"},"fold":0,"round":1},"backend_identity":"v28","evaluator_identity":"v28","args":args}),
    )
}
async fn count(c: &Checkpoints, role: &str, args: Value, counter: &AtomicUsize) -> Result<Value> {
    c.call(role, "task", 0, 1, input(role, args), async {
        Ok(json!(counter.fetch_add(1, Ordering::SeqCst)))
    })
    .await
}
fn record_path(root: &std::path::Path) -> PathBuf {
    fs::read_dir(root.join("stage-checkpoints"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_some_and(|e| e == "json"))
        .unwrap()
}

#[tokio::test]
async fn exact_upstream_reuse_and_role_rerun_force_learning_and_every_later_call() {
    let root = LocalRoot::new();
    let calls = AtomicUsize::new(0);
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let roles = [
        "encode",
        "decode",
        "aggregate",
        "learn",
        "aggregate",
        "evaluate_alignment",
    ];
    let mut values = vec![];
    for role in roles {
        values.push(count(&parent, role, json!({}), &calls).await.unwrap());
    }
    parent.finish().unwrap();
    let child = Checkpoints::new(
        root.child("child"),
        Some(parent_root),
        Some("aggregate".into()),
    )
    .unwrap();
    for (i, role) in roles.into_iter().enumerate() {
        let value = count(&child, role, json!({}), &calls).await.unwrap();
        if i < 2 {
            assert_eq!(value, values[i]);
        } else {
            assert_ne!(value, values[i]);
        }
    }
    let summary = child.finish().unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 10);
    assert_eq!(summary["counts"]["reused"], 2);
    assert_eq!(summary["counts"]["forced_downstream"], 4);
    assert_eq!(summary["rerun_selector_matched"], true);
    assert!(summary["actions"][0]["reused_from"]["record_hash"].is_string());
}

#[tokio::test]
async fn repeated_identical_inputs_preserve_prior_call_order() {
    let root = LocalRoot::new();
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let calls = AtomicUsize::new(0);
    for _ in 0..2 {
        count(&parent, "encode", json!({}), &calls).await.unwrap();
    }
    let child = Checkpoints::new(root.child("child"), Some(parent_root), None).unwrap();
    assert_eq!(
        count(&child, "encode", json!({}), &calls).await.unwrap(),
        json!(0)
    );
    assert_eq!(
        count(&child, "encode", json!({}), &calls).await.unwrap(),
        json!(1)
    );
    assert_eq!(
        count(&child, "encode", json!({}), &calls).await.unwrap(),
        json!(2)
    );
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 2);
}

#[tokio::test]
async fn typed_parent_output_mismatch_poisoned_session_cannot_finalize() {
    let root = LocalRoot::new();
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    count(&parent, "encode", json!({}), &AtomicUsize::new(0))
        .await
        .unwrap();
    let child = Checkpoints::new(root.child("child"), Some(parent_root), None).unwrap();
    let result: Result<Prompts> = child
        .call("encode", "task", 0, 1, input("encode", json!({})), async {
            panic!("must never execute on malformed typed parent output")
        })
        .await;
    assert!(result.is_err());
    assert!(child.finish().is_err());
    assert_eq!(child.summary()["persistence_failed"], true);
}

#[tokio::test]
async fn exact_key_selector_and_upstream_outputs_are_typed_and_canonical() {
    let root = LocalRoot::new();
    let calls = AtomicUsize::new(0);
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let first = count(&parent, "encode", json!({"b":2,"a":1}), &calls)
        .await
        .unwrap();
    count(&parent, "decode", json!({"nlfp":first}), &calls)
        .await
        .unwrap();
    let selector = parent.summary()["actions"][1]["key"]
        .as_str()
        .unwrap()
        .to_owned();
    let child = Checkpoints::new(root.child("child"), Some(parent_root), Some(selector)).unwrap();
    assert_eq!(
        count(&child, "encode", json!({"a":1,"b":2}), &calls)
            .await
            .unwrap(),
        first
    );
    count(&child, "decode", json!({"nlfp":first}), &calls)
        .await
        .unwrap();
    assert_eq!(child.finish().unwrap()["counts"]["forced_downstream"], 1);
    assert_eq!(calls.load(Ordering::SeqCst), 3);
}

#[tokio::test]
async fn prompt_feedback_input_scope_and_role_changes_miss() {
    let root = LocalRoot::new();
    let calls = AtomicUsize::new(0);
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let args = json!({"prompts":{"encoder":"a"},"feedback":{"alignment":"a"},"candidate":"a","skills":["a"]});
    count(&parent, "encode", args.clone(), &calls)
        .await
        .unwrap();
    let child = Checkpoints::new(root.child("child"), Some(parent_root), None).unwrap();
    for field in ["prompts", "feedback", "candidate", "skills"] {
        let mut changed = args.clone();
        changed[field] = json!("changed");
        count(&child, "encode", changed, &calls).await.unwrap();
    }
    count(&child, "decode", args.clone(), &calls).await.unwrap();
    for field in ["model", "budgets", "dataset", "adapter_revision"] {
        let mut changed = input("encode", args.clone());
        changed["scope"]["config"][field] = json!("changed");
        child
            .call("encode", "task", 0, 1, changed, async {
                Ok::<_, anyhow::Error>(json!(calls.fetch_add(1, Ordering::SeqCst)))
            })
            .await
            .unwrap();
    }
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 0);
    assert_eq!(calls.load(Ordering::SeqCst), 10);
}

#[tokio::test]
async fn explicit_frozen_upstream_allows_only_adapter_revision_change() {
    let root = LocalRoot::new();
    let calls = AtomicUsize::new(0);
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    count(&parent, "encode", json!({}), &calls).await.unwrap();
    let child = Checkpoints::new(
        root.child("child"),
        Some(parent_root),
        Some("aggregate".into()),
    )
    .unwrap();
    let mut changed = input("encode", json!({}));
    changed["scope"]["config"]["adapter_revision"] = json!("v29");
    changed["backend_identity"] = json!("v29");
    changed["evaluator_identity"] = json!("v29");
    child
        .call("encode", "task", 0, 1, changed.clone(), async {
            Ok::<_, anyhow::Error>(json!(calls.fetch_add(1, Ordering::SeqCst)))
        })
        .await
        .unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(
        child.summary()["actions"][0]["reused_from"]["parent_adapter_revision"],
        "v28"
    );
    assert_eq!(
        child.summary()["actions"][0]["reused_from"]["current_adapter_revision"],
        "v29"
    );
    changed["scope"]["config"]["model"] = json!("other-model");
    child
        .call("encode", "task", 0, 1, changed, async {
            Ok::<_, anyhow::Error>(json!(calls.fetch_add(1, Ordering::SeqCst)))
        })
        .await
        .unwrap();
    count(&child, "aggregate", json!({}), &calls).await.unwrap();
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 1);
}

#[tokio::test]
async fn phase_training_records_fold_round_and_other_semantics_still_miss_when_frozen() {
    let root = LocalRoot::new();
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let calls = AtomicUsize::new(0);
    let args = json!({"phase":"reconstruction","records":[{"suggestion":"a"}]});
    count(&parent, "learn", args.clone(), &calls).await.unwrap();
    let child = Checkpoints::new(
        root.child("child"),
        Some(parent_root),
        Some("aggregate".into()),
    )
    .unwrap();
    for field in ["phase", "records"] {
        let mut changed = args.clone();
        changed[field] = json!("changed");
        count(&child, "learn", changed, &calls).await.unwrap();
    }
    for field in ["dataset", "model", "budgets"] {
        let mut changed = input("learn", args.clone());
        changed["scope"]["config"][field] = json!("changed");
        child
            .call("learn", "task", 0, 1, changed, async {
                Ok::<_, anyhow::Error>(json!(calls.fetch_add(1, Ordering::SeqCst)))
            })
            .await
            .unwrap();
    }
    for field in ["fold", "round"] {
        let mut changed = input("learn", args.clone());
        changed["scope"][field] = json!(2);
        child
            .call(
                "learn",
                "task",
                if field == "fold" { 2 } else { 0 },
                if field == "round" { 2 } else { 1 },
                changed,
                async { Ok::<_, anyhow::Error>(json!(calls.fetch_add(1, Ordering::SeqCst))) },
            )
            .await
            .unwrap();
    }
    count(&child, "aggregate", json!({}), &calls).await.unwrap();
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 0);
    assert_eq!(calls.load(Ordering::SeqCst), 9);
}

#[tokio::test]
async fn errors_and_infrastructure_outputs_are_not_reused() {
    let root = LocalRoot::new();
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let failed: Result<Value> = parent
        .call("encode", "task", 0, 1, input("encode", json!({})), async {
            anyhow::bail!("private error detail")
        })
        .await;
    assert!(failed.is_err());
    parent
        .call(
            "alignment",
            "task",
            0,
            1,
            input("alignment", json!({})),
            async {
                Ok::<_, anyhow::Error>(
                    json!({"status":"infrastructure_error","reason":"authorized output"}),
                )
            },
        )
        .await
        .unwrap();
    assert_eq!(parent.summary()["counts"]["failed"], 2);
    let child = Checkpoints::new(root.child("child"), Some(parent_root), None).unwrap();
    let calls = AtomicUsize::new(0);
    count(&child, "encode", json!({}), &calls).await.unwrap();
    count(&child, "alignment", json!({}), &calls).await.unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 0);
}

#[tokio::test]
async fn parent_tamper_schema_role_input_and_malformed_json_fail_closed() {
    for kind in ["output", "schema", "role", "input", "malformed"] {
        let root = LocalRoot::new();
        let parent_root = root.child("parent");
        let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
        count(&parent, "encode", json!({}), &AtomicUsize::new(0))
            .await
            .unwrap();
        let path = record_path(&parent_root);
        let mut record: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        if kind == "malformed" {
            fs::write(path, b"{bad").unwrap();
        } else {
            match kind {
                "output" => record["output"] = json!("tampered"),
                "schema" => record["schema"] = json!("other"),
                "role" => record["role"] = json!("decode"),
                "input" => record["input"]["args"] = json!("changed"),
                _ => unreachable!(),
            }
            fs::write(path, serde_json::to_vec(&record).unwrap()).unwrap();
        }
        assert!(
            Checkpoints::new(root.child("child"), Some(parent_root), None).is_err(),
            "{kind}"
        );
    }
}

#[tokio::test]
async fn invalid_selector_does_not_mark_complete_and_summary_is_readable_during_call() {
    let root = LocalRoot::new();
    let c = Checkpoints::new(root.child("child"), None, Some("never".into())).unwrap();
    c.call("encode", "task", 0, 1, input("encode", json!({})), async {
        assert_eq!(c.summary()["counts"]["pending"], 1);
        assert!(c.finish().is_err());
        Ok::<_, anyhow::Error>(json!("output"))
    })
    .await
    .unwrap();
    assert!(c.finish().is_err());
    assert_eq!(c.summary()["finished"], false);
    assert_eq!(c.summary()["rerun_selector_matched"], false);
    assert!(!root.child("child").join("stagewise-summary.json").exists());
}

#[tokio::test]
async fn cancellation_is_interrupted_unknown_and_cannot_finalize_or_reuse() {
    use std::{
        future::Future,
        task::{Context, Poll, Waker},
    };
    let root = LocalRoot::new();
    let parent_root = root.child("parent");
    let parent = Checkpoints::new(parent_root.clone(), None, None).unwrap();
    let mut call = Box::pin(parent.call::<Value, _>(
        "encode",
        "task",
        0,
        1,
        input("encode", json!({})),
        std::future::pending(),
    ));
    assert!(matches!(
        call.as_mut().poll(&mut Context::from_waker(Waker::noop())),
        Poll::Pending
    ));
    assert_eq!(parent.summary()["counts"]["pending"], 1);
    drop(call);
    assert_eq!(parent.summary()["counts"]["pending"], 0);
    assert_eq!(parent.summary()["counts"]["interrupted_unknown"], 1);
    assert_eq!(
        parent.summary()["actions"][0]["status"],
        "interrupted_unknown"
    );
    assert!(parent.finish().is_err());
    let record: Checkpoint =
        serde_json::from_slice(&fs::read(record_path(&parent_root)).unwrap()).unwrap();
    assert_eq!(record.status, "interrupted_unknown");
    assert!(record.output.is_none());
    let child = Checkpoints::new(root.child("child"), Some(parent_root), None).unwrap();
    let calls = AtomicUsize::new(0);
    count(&child, "encode", json!({}), &calls).await.unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(child.finish().unwrap()["counts"]["reused"], 0);
}

#[tokio::test]
async fn private_reference_and_raw_feedback_stay_out_of_input_journal() {
    let root = LocalRoot::new();
    let c = Checkpoints::new(root.child("parent"), None, None).unwrap();
    let private = "PRIVATE_REFERENCE_PLAINTEXT_73";
    let raw_rationale = "PRIVATE_EVALUATOR_RATIONALE_91";
    let args = json!({"reference_hash":hash(&json!(private)),"prompts":{"encoder":"public prompt","generator":"public generation","decoder":"public decoder"},"skills":[{"id":"public","content":"skill"}],"feedback":{"alignment":{"evidence":raw_rationale}},"records":[{"error":raw_rationale}],"fixed":{"validation":raw_rationale}});
    count(&c, "reconstruct", args, &AtomicUsize::new(0))
        .await
        .unwrap();
    let journal = fs::read_to_string(c.root.join("journal.jsonl")).unwrap();
    assert!(!journal.contains(private));
    assert!(!journal.contains(raw_rationale));
    assert!(journal.contains("public prompt"));
    assert_eq!(
        c.summary()["actions"][0]["input_metadata"]["/args/prompts/encoder"]["sha256"],
        hash(&json!("public prompt"))
    );
    let aggregate = json!({"prompts":{"encoder":"learned","generator":"learned-g","decoder":"learned-d"},"skill_updates":[]});
    c.call(
        "aggregate",
        "task",
        0,
        1,
        input("aggregate", json!({})),
        async { Ok::<_, anyhow::Error>(aggregate.clone()) },
    )
    .await
    .unwrap();
    count(
        &c,
        "encode",
        json!({"prompts":aggregate["prompts"]}),
        &AtomicUsize::new(0),
    )
    .await
    .unwrap();
    let actions = c.summary()["actions"].clone();
    assert_eq!(
        actions[1]["output_metadata"]["/prompts/generator"],
        actions[2]["input_metadata"]["/args/prompts/generator"]
    );
    c.call(
        "evaluate_alignment",
        "task",
        0,
        1,
        input(
            "evaluate_alignment",
            json!({"reference_hash":hash(&json!(private))}),
        ),
        async {
            Ok::<_, anyhow::Error>(
                json!({"status":"pass","receipt":"real-receipt","evidence":raw_rationale}),
            )
        },
    )
    .await
    .unwrap();
    let journal = fs::read_to_string(c.root.join("journal.jsonl")).unwrap();
    assert!(!journal.contains(raw_rationale));
    assert!(!c.summary().to_string().contains(raw_rationale));
    assert!(!c.finish().unwrap().to_string().contains(private));
    let typed = fs::read_dir(&c.root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| {
            p.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("evaluate_alignment--")
        })
        .unwrap();
    assert!(fs::read_to_string(typed).unwrap().contains(raw_rationale));
}
