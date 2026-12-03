use super::*;

/// Rejudge immutable saved endpoints with the production independent alignment
/// evaluator. Only the evaluator sees private Lean and executable references.
#[tokio::test]
#[ignore = "explicit real-model intent-alignment replay of saved endpoints"]
async fn saved_intent_alignment_replay_live() -> Result<()> {
    use crate::datasets::{
        RepositoryRoots, load_clever_canonical_python, load_original_private_reference,
    };
    use crate::runtime::{
        circuit::{Circuit, Policy, atomic_json},
        llm::LlmClient,
    };
    use futures_util::{StreamExt, stream};
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let previous = std::path::PathBuf::from(std::env::var("NLSPEC_REJUDGE_PREVIOUS")?);
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_REJUDGE_OUTPUT")?);
    ensure!(!output.exists(), "fresh intent rejudgment output required");
    let status: Value =
        serde_json::from_slice(&std::fs::read(previous.join("native-status.json"))?)?;
    let saved_config_path = status["provenance"]["config"]
        .as_str()
        .context("saved config path missing")?;
    let saved_config: Value = serde_json::from_slice(&std::fs::read(saved_config_path)?)?;
    ensure!(
        status["workflow_completed"] == true
            && status["provenance"]["bridge_profile"] == "paper"
            && saved_config["bridge_predefined"] == true,
        "replay requires completed paper-profile Original run"
    );
    let allowed: Option<std::collections::BTreeSet<String>> =
        std::env::var("NLSPEC_REJUDGE_IDS").ok().map(|raw| {
            raw.split(',')
                .map(str::trim)
                .map(str::to_owned)
                .filter(|s| !s.is_empty())
                .collect()
        });
    let roots = RepositoryRoots::new(
        project.join("clever/src/lean4/human_eval"),
        project.join("clever-improving/CleverDataset/Original"),
        project.join("verina/datasets/verina"),
    );
    let identity: Value = serde_json::from_slice(&std::fs::read(
        previous.join("bridge/fold/0/evaluation/0.json"),
    )?)?;
    let rows = identity["binding"]["identity"]["tasks"]
        .as_array()
        .context("saved task identities missing")?;
    let mut items = Vec::new();
    for row in rows {
        let task: PublicTask = serde_json::from_value(row["public"].clone())?;
        if allowed.as_ref().is_some_and(|ids| !ids.contains(task.id())) {
            continue;
        }
        let number = task.id().trim_start_matches("clever_");
        let mut found = None;
        for fold in 0..2 {
            let endpoint = previous.join(format!("bridge/fold/{fold}/endpoint/{number}.json"));
            let prior = previous.join(format!("bridge/fold/{fold}/evaluation/{number}.json"));
            if endpoint.is_file() && prior.is_file() {
                found = Some((fold, endpoint, prior));
                break;
            }
        }
        let (fold, endpoint_path, prior_path) =
            found.context("saved endpoint/evaluation pair missing")?;
        let endpoint: Value = serde_json::from_slice(&std::fs::read(&endpoint_path)?)?;
        let prior: Value = serde_json::from_slice(&std::fs::read(&prior_path)?)?;
        ensure!(
            endpoint["payload"]["task_id"] == task.id(),
            "saved endpoint/task mismatch"
        );
        let candidate = n(endpoint["payload"]["spec"]
            .as_str()
            .context("saved candidate missing")?);
        let formal = load_original_private_reference(&roots, task.id())?;
        let program = load_clever_canonical_python(&roots, task.id())?
            .context("reference program missing")?;
        let revision = sha256(format!("{}\n{}", formal, program).as_bytes())?;
        ensure!(
            row["reference_revision"] == revision,
            "saved private reference revision changed"
        );
        items.push((
            task,
            candidate,
            Reference::new(n(revision), n(formal), Some(n(program))),
            fold,
            endpoint_path,
            prior_path,
            prior["payload"]["alignment"].clone(),
        ));
    }
    ensure!(
        !items.is_empty() && allowed.as_ref().is_none_or(|ids| ids.len() == items.len()),
        "requested replay IDs were not found exactly once"
    );
    std::fs::create_dir_all(&output)?;
    let circuit = Circuit::open(output.join("control"), Policy::default()).await?;
    let client =
        LlmClient::from_environment_with_limit(project, &output, "gpt-6-luna", circuit.clone(), 4)
            .await?;
    let runtime = Arc::new(Runtime::new(client.clone(), project, output.join("lean-work")).await?);
    let adapter = BridgeAdapter {
        fast: false,
        runtime: runtime.clone(),
    };
    let config = super::super::paper_bridge_config_for_scope("gpt-6-luna", "smoke");
    let contract =
        crate::bridge::common::PromptLibrary::new(project).load("rust_bridge_intent_alignment")?;
    let contract_sha256 = sha256(contract.as_bytes())?;
    let mut results = stream::iter(items.iter().map(|(task,candidate,reference,fold,endpoint,prior,old)| {
        let circuit = circuit.clone();
        let output = output.clone();
        let config = &config;
        let adapter = &adapter;
        let contract_sha256 = &contract_sha256;
        async move {
            let scope = Scope { config, fold: *fold, round: 0 };
            let result = tokio::time::timeout(std::time::Duration::from_secs(360), circuit.supervise(
                adapter.evaluate(scope, Channel::Alignment, EvaluationInput {
                    task, reference, candidate, fixed: None,
                })
            )).await.context("alignment rejudgment timeout")??;
            let receipt = json!({"schema":"saved-intent-alignment/v1","task_id":task.id(),
                "source_sha256":sha256(candidate.as_str().as_bytes())?,
                "reference_revision":reference.revision(),"intent_contract_sha256":contract_sha256,
                "previous_endpoint":endpoint,"previous_evaluation":prior,
                "previous_alignment":old,"new_alignment":result,
                "scope":"independent judge-only replay; no generation, repair, learning, or old-score mutation"});
            atomic_json(&output.join(format!("{}.json",task.id())), &receipt)?;
            Ok::<_,anyhow::Error>(receipt)
        }
    })).buffer_unordered(4).collect::<Vec<_>>().await;
    results.sort_by_key(|r| {
        r.as_ref()
            .ok()
            .and_then(|x| x["task_id"].as_str())
            .unwrap_or("")
            .to_owned()
    });
    let complete = results.iter().filter(|r| r.is_ok()).count();
    let summary = json!({"schema":"saved-intent-alignment-summary/v1","previous":previous,
        "adapter_revision":REVISION,"intent_contract_sha256":contract_sha256,
        "requested":items.len(),"completed":complete,"api_circuit_latched":circuit.state().await?.latched,
        "results":results.iter().map(|r| match r { Ok(v)=>json!({"task_id":v["task_id"],"old":v["previous_alignment"]["status"],"new":v["new_alignment"]["status"]}), Err(e)=>json!({"error":format!("{e:#}")}) }).collect::<Vec<_>>()});
    atomic_json(&output.join("summary.json"), &summary)?;
    runtime.shutdown_lean_repl().await?;
    client.mark_interrupted().await?;
    ensure!(
        complete == items.len(),
        "{}/{} intent judgments completed",
        complete,
        items.len()
    );
    Ok(())
}

/// Independent second judgment of a saved evaluation. Reference material is
/// supplied only to the judge, never to encoding or candidate generation.
#[tokio::test]
#[ignore = "explicit real-model alignment rejudgment of one saved endpoint"]
async fn targeted_saved_alignment_rejudge_live() -> Result<()> {
    use crate::datasets::{
        RepositoryRoots, load_clever_canonical_python, load_original_private_reference,
    };
    use crate::runtime::{
        circuit::{Circuit, Policy, atomic_json},
        llm::LlmClient,
    };
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_OUTPUT")?);
    let previous = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_PREVIOUS")?);
    let tasks: Vec<PublicTask> = serde_json::from_slice(&std::fs::read(std::env::var(
        "NLSPEC_TARGETED_PUBLIC_TASKS",
    )?)?)?;
    ensure!(tasks.len() == 1, "one saved judgment per diagnostic");
    ensure!(!output.exists(), "fresh rejudgment output required");
    std::fs::create_dir_all(&output)?;
    let task = &tasks[0];
    let endpoint_path = previous.join(format!(
        "bridge/fold/1/endpoint/{}.json",
        task.id().trim_start_matches("clever_")
    ));
    let evaluation_path = previous.join(format!(
        "bridge/fold/1/evaluation/{}.json",
        task.id().trim_start_matches("clever_")
    ));
    let endpoint: Value = serde_json::from_slice(&std::fs::read(&endpoint_path)?)?;
    let prior: Value = serde_json::from_slice(&std::fs::read(&evaluation_path)?)?;
    let payload = &endpoint["payload"];
    let candidate = Candidate {
        nlfp: n(payload["nlfp"].as_str().context("saved NLFP missing")?),
        spec: n(payload["spec"].as_str().context("saved source missing")?),
    };
    let roots = RepositoryRoots::new(
        project.join("clever/src/lean4/human_eval"),
        project.join("clever-improving/CleverDataset/Original"),
        project.join("verina/datasets/verina"),
    );
    let reference = load_original_private_reference(&roots, task.id())?;
    let status: Value =
        serde_json::from_slice(&std::fs::read(previous.join("native-status.json"))?)?;
    let saved_config_path = status["provenance"]["config"]
        .as_str()
        .context("saved config path missing")?;
    let saved_config: Value = serde_json::from_slice(&std::fs::read(saved_config_path)?)?;
    ensure!(
        status["provenance"]["bridge_profile"] == "paper"
            && saved_config["bridge_predefined"] == true,
        "saved rejudgment requires paper-profile Original reference"
    );
    let canonical_python = load_clever_canonical_python(&roots, task.id())?;
    let reference_revision = sha256(
        format!(
            "{}\n{}",
            reference,
            canonical_python.as_deref().unwrap_or("")
        )
        .as_bytes(),
    )?;
    let bound_revision = prior["binding"]["identity"]["tasks"]
        .as_array()
        .context("saved task identities missing")?
        .iter()
        .find(|row| row["public"]["id"] == task.id())
        .context("saved public task identity missing")?["reference_revision"]
        .as_str()
        .context("saved reference revision missing")?;
    ensure!(
        reference_revision == bound_revision,
        "current Original reference differs from saved run identity"
    );
    let circuit = Circuit::open(output.join("control"), Policy::default()).await?;
    let client =
        LlmClient::from_environment_with_limit(project, &output, "gpt-6-luna", circuit.clone(), 1)
            .await?;
    let runtime = Arc::new(Runtime::new(client.clone(), project, output.join("lean-work")).await?);
    let adapter = BridgeAdapter {
        fast: false,
        runtime: runtime.clone(),
    };
    let config = super::super::bridge_config("gpt-6-luna", false);
    let scope = Scope {
        config: &config,
        fold: 1,
        round: 0,
    };
    let judgment = tokio::time::timeout(
        std::time::Duration::from_secs(360),
        circuit.supervise(adapter.alignment(
            scope,
            &AlignmentInput {
                task,
                reference_spec: &reference,
                reference_program: canonical_python.as_deref(),
                candidate: &candidate,
            },
        )),
    )
    .await
    .context("alignment rejudgment timeout")??;
    atomic_json(
        &output.join("comparison.json"),
        &json!({
            "schema":"saved-alignment-rejudgment/v1", "task_id":task.id(),
            "source_sha256":sha256(candidate.spec.as_str().as_bytes())?,
            "previous_endpoint":endpoint_path,"previous_evaluation":evaluation_path,
            "previous_alignment":prior["payload"]["alignment"],"new_alignment":judgment,
            "scope":"judge-only replay; no generation, no old-score mutation"
        }),
    )?;
    runtime.shutdown_lean_repl().await?;
    client.mark_interrupted().await?;
    Ok(())
}

/// Development diagnostics, deliberately separate from smoke/full accuracy.
/// Uses real configured models and public task wording only. Never auto-runs.
#[tokio::test]
#[ignore = "explicit real gpt-6-luna diagnostic; writes fresh receipts, no full experiment"]
async fn targeted_public_generation_live() -> Result<()> {
    use crate::runtime::{
        circuit::{Circuit, Policy, atomic_json},
        llm::LlmClient,
    };
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let output = std::path::PathBuf::from(
        std::env::var("NLSPEC_TARGETED_OUTPUT").context("set fresh NLSPEC_TARGETED_OUTPUT")?,
    );
    ensure!(!output.exists(), "fresh diagnostic output required");
    std::fs::create_dir_all(&output)?;
    let public_file = std::path::PathBuf::from(
        std::env::var("NLSPEC_TARGETED_PUBLIC_TASKS").context("set public-only task JSON")?,
    );
    let tasks: Vec<PublicTask> = serde_json::from_slice(&std::fs::read(&public_file)?)?;
    ensure!(
        !tasks.is_empty() && tasks.len() <= 3,
        "diagnostic requires one to three public tasks"
    );
    let circuit = Circuit::open(output.join("control"), Policy::default()).await?;
    let client =
        LlmClient::from_environment_with_limit(project, &output, "gpt-6-luna", circuit.clone(), 1)
            .await?;
    let runtime = Arc::new(Runtime::new(client.clone(), project, output.join("lean-work")).await?);
    let adapter = BridgeAdapter {
        fast: false,
        runtime: runtime.clone(),
    };
    let paper_protocol = std::env::var("NLSPEC_TARGETED_PAPER").as_deref() == Ok("1");
    let config = if paper_protocol {
        super::super::paper_bridge_config_for_scope("gpt-6-luna", "smoke")
    } else {
        super::super::bridge_config("gpt-6-luna", false)
    };
    let scope = Scope {
        config: &config,
        fold: 0,
        round: 0,
    };
    let library = crate::bridge::common::PromptLibrary::new(project);
    let prompts = Prompts {
        encoder: n(
            "Formalize the current public task, retaining its output obligations and any unresolved public choices.",
        ),
        generator: if paper_protocol {
            n(library.load("rust_bridge_experiment_manual")?)
        } else {
            n(
                "Generate a specification predicate over the supplied implementation using the public task.",
            )
        },
        decoder: if paper_protocol {
            n(library.load("rust_bridge_guidance")?)
        } else {
            n(
                "Preserve public obligations in the generated Lean specification and inspect connected output relations.",
            )
        },
    };
    atomic_json(
        &output.join("diagnostic-status.json"),
        &json!({"schema":"bridge-targeted-development/v1","status":"running","revision":REVISION,"model":"gpt-6-luna","tasks":tasks.iter().map(PublicTask::id).collect::<Vec<_>>(),"paper_protocol":paper_protocol,"protocol":"public-only encode/decode/review/compile, no training or private alignment","cases_visible_to_generation":false,"full_accuracy_claim":false}),
    )?;
    let mut observations = Vec::new();
    let run = tokio::time::timeout(std::time::Duration::from_secs(900), circuit.supervise(async {
        for task in &tasks {
            let result: Result<Value> = async {
                let nlfp = adapter.encode(scope, GenerationInput { task, prompts: &prompts, skills: &[] }).await?;
                let spec = adapter.decode_with_skills(scope, GenerationInput { task, prompts: &prompts, skills: &[] }, &nlfp).await?;
                let mut candidate = Candidate { nlfp, spec };
                let mut compiled = adapter.compile(scope, task, &candidate).await?;
                if matches!(compiled, Evidence::Fail { .. }) {
                    let feedback = Feedback {
                        alignment: unknown("public-only compiler diagnostic; no private alignment"),
                        compilation: compiled,
                        computable: None,
                        canonical: None,
                    };
                    candidate = adapter.repair(scope, GenerationInput { task, prompts: &prompts, skills: &[] }, &candidate, &feedback).await?;
                    compiled = adapter.compile(scope, task, &candidate).await?;
                }
                atomic_json(&output.join(format!("{}-candidate.json", task.id())), &json!({"candidate":candidate,"compilation":compiled,"full_accuracy_claim":false}))?;
                ensure!(matches!(compiled, Evidence::Pass { .. }), "candidate compilation did not pass: {compiled:?}");
                // Public diagnostic probes are chosen only after generation;
                // they do not authorize repair and are not held-out scores.
                let probes = match task.id() {
                    "clever_0" => vec![],
                    "clever_57" => vec![(Point { arguments: vec![json!([1,3,2])], output: json!(true) }, false), (Point { arguments: vec![json!([1,3,2])], output: json!(false) }, true), (Point { arguments: vec![json!([1,2,3])], output: json!(true) }, true)],
                    "clever_60" => vec![(Point { arguments: vec![json!(1)], output: json!(1) }, true), (Point { arguments: vec![json!(2)], output: json!(3) }, true), (Point { arguments: vec![json!(2)], output: json!(1) }, false)],
                    "clever_99" => vec![(Point { arguments: vec![json!("1")], output: json!({"none":true}) }, false), (Point { arguments: vec![json!("1")], output: json!({"some":1}) }, true)],
                    "clever_1" => vec![
                        (Point { arguments: vec![json!("() (())")], output: json!(["()", "(())"]) }, true),
                        (Point { arguments: vec![json!("() (())")], output: json!(["()(())"]) }, false),
                    ],
                    "clever_20" => vec![
                        (Point { arguments: vec![json!([0, 1, 3])], output: json!({"tuple":[0, 1]}) }, true),
                        (Point { arguments: vec![json!([0, 1, 3])], output: json!({"tuple":[0, 3]}) }, false),
                        (Point { arguments: vec![json!([1, 2, 1])], output: json!({"tuple":[1, 1]}) }, true),
                    ],
                    // Original public wording does not decide whether empty
                    // prefixes count, so no reference-derived point is valid.
                    "clever_14" => vec![],
                    "clever_17" => vec![
                        (Point { arguments: vec![json!("o")], output: json!([4]) }, true),
                        (Point { arguments: vec![json!("o")], output: json!([2]) }, false),
                    ],
                    "clever_19" => vec![
                        (Point { arguments: vec![json!("three one three")], output: json!("one three three") }, true),
                        (Point { arguments: vec![json!("three one three")], output: json!("one one three") }, false),
                        (Point { arguments: vec![json!("")], output: json!("arbitrary") }, true),
                    ],
                    "clever_10" => vec![
                        (Point { arguments: vec![json!("ab")], output: json!("aba") }, true),
                        (Point { arguments: vec![json!("ab")], output: json!("abba") }, false),
                    ],
                    // The original public integer-boundary wording is
                    // inconsistent with its remainder bound; record it as
                    // unresolved instead of importing a reference point.
                    "clever_2" => vec![],
                    "clever_13" => vec![
                        (Point { arguments: vec![json!(6), json!(9)], output: json!(3) }, true),
                        (Point { arguments: vec![json!(6), json!(9)], output: json!(1) }, false),
                        (Point { arguments: vec![json!(0), json!(0)], output: json!(0) }, true),
                        (Point { arguments: vec![json!(0), json!(0)], output: json!(1) }, false),
                    ],
                    "clever_16" => vec![
                        (Point { arguments: vec![json!("Aa")], output: json!(1) }, true),
                        (Point { arguments: vec![json!("Aa")], output: json!(2) }, false),
                        (Point { arguments: vec![json!("")], output: json!(0) }, true),
                    ],
                    _ => anyhow::bail!("unregistered public development probes"),
                };
                let mut checked = Vec::new();
                for (point, expected) in probes {
                    let outcome = runtime.point_truth_with_receipt(&support(task), candidate.spec.as_str(), &point, false).await?;
                    let observed = outcome.proven.as_ref().map(|(truth, _)| *truth);
                    checked.push(json!({"point":point,"expected_candidate_truth_from_public_reading":expected,"observed":observed,"receipt":outcome.audit_receipt,"status":match observed {Some(actual) if actual == expected => "checked", Some(_) => "disagreement", None => "unknown"}}));
                }
                let result = json!({"task_id":task.id(),"candidate":candidate,"compilation":compiled,"probes":checked});
                atomic_json(&output.join(format!("{}.json",task.id())), &result)?;
                Ok(result)
            }.await;
            observations.push(match result { Ok(value) => value, Err(error) => json!({"task_id":task.id(),"error":format!("{error:#}"),"status":"failed_or_unknown"}) });
            atomic_json(&output.join("diagnostic-observations.json"), &observations)?;
            if circuit.state().await?.latched { anyhow::bail!("diagnostic API circuit latched"); }
        }
        Ok::<(), anyhow::Error>(())
    })).await.unwrap_or_else(|_| Err(anyhow::anyhow!("targeted diagnostic wall timeout; preserve unknown usage")));
    let shutdown = runtime.shutdown_lean_repl().await;
    client.mark_interrupted().await?;
    atomic_json(
        &output.join("diagnostic-status.json"),
        &json!({"schema":"bridge-targeted-development/v1","status":if run.is_err() {"stopped_error"} else if observations.iter().all(|v| v.get("error").is_none()) {"finished"} else {"finished_with_task_errors"},"error":run.as_ref().err().map(|e|format!("{e:#}")),"revision":REVISION,"observations":observations.len(),"full_accuracy_claim":false,"circuit":circuit.state().await?}),
    )?;
    shutdown?;
    run
}

/// Replays public review validation only; no model calls, source mutation or old-label rewrite.
#[test]
#[ignore = "explicit saved-public-review replay; requires diagnostic paths"]
fn targeted_saved_public_review_binding_replay() -> Result<()> {
    use crate::runtime::circuit::atomic_json;
    let input = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_REVIEW_RECEIPTS")?);
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_REPLAY_OUTPUT")?);
    ensure!(!output.exists(), "fresh replay result required");
    let mut rows = Vec::new();
    for entry in std::fs::read_dir(input)? {
        let path = entry?.path();
        if path.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }
        let value: Value = serde_json::from_slice(&std::fs::read(&path)?)?;
        if value["validation_error"]
            != "repair grounding lacks bounded delta/rationale or exact public citation"
        {
            continue;
        }
        let task: PublicTask = serde_json::from_value(value["public_task"].clone())?;
        let nlfp: NonEmpty = serde_json::from_value(value["nlfp"].clone())?;
        let source = value["source"]
            .as_str()
            .context("saved public source missing")?;
        let review: SemanticReview = serde_json::from_value(value["original_review"].clone())?;
        // No support citation is broadened here. An empty support inventory is
        // conservative; no call to private reference loading occurs.
        let data = semantic_review_data(&task, &nlfp, source, json!({}));
        let rebound = ReviewedSemantic::bind(review, &data);
        rows.push(json!({"receipt_file":path.file_name().unwrap().to_string_lossy(),"task_id":task.id(),"previous_error":value["validation_error"],"current_error":rebound.validation_error,"route":rebound.repair_route,"effective_status":rebound.effective_status,"grounding_statuses":rebound.review.findings.iter().map(|f|f.repair_grounding.as_ref().map(|g|g.status)).collect::<Vec<_>>(),"correction_executed":false}));
    }
    ensure!(!rows.is_empty(), "no matching saved public binding errors");
    atomic_json(
        &output,
        &json!({"schema":"public-review-binding-replay/v1","revision":REVISION,"selected_receipts":rows.len(),"context_now_bound":rows.iter().filter(|v|v["current_error"].is_null()).count(),"still_unbound":rows.iter().filter(|v|!v["current_error"].is_null()).count(),"scope":"validation replay only; public support inventory empty; no API/Lean, no repair or old score mutation","rows":rows}),
    )?;
    Ok(())
}

#[test]
#[ignore = "explicit source-bound diagnostic replay; no API or old-score mutation"]
fn targeted_saved_public_readiness_replay() -> Result<()> {
    use crate::runtime::circuit::atomic_json;
    let input = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_REVIEW_RECEIPTS")?);
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_READINESS_OUTPUT")?);
    let hashes: Vec<String> = serde_json::from_slice(&std::fs::read(std::env::var(
        "NLSPEC_TARGETED_SOURCE_HASHES",
    )?)?)?;
    ensure!(!output.exists(), "fresh diagnostic replay required");
    let mut rows = Vec::new();
    for entry in std::fs::read_dir(input)? {
        let path = entry?.path();
        if path.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }
        let value: Value = serde_json::from_slice(&std::fs::read(&path)?)?;
        if !hashes
            .iter()
            .any(|h| value["source_sha256"].as_str() == Some(h.as_str()))
        {
            continue;
        }
        let task: PublicTask = serde_json::from_value(value["public_task"].clone())?;
        let nlfp: NonEmpty = serde_json::from_value(value["nlfp"].clone())?;
        let source = value["source"].as_str().context("missing public source")?;
        let data = semantic_review_data(&task, &nlfp, source, json!({}));
        let observation = if value["review"].is_object() {
            Some(ReviewedSemantic::bind(
                serde_json::from_value(value["review"].clone())?,
                &data,
            ))
        } else {
            None
        };
        let diagnostic = readiness::candidate_readiness(&data, observation.as_ref())?;
        ensure!(
            diagnostic.matches_context(&data)?,
            "readiness source binding mismatch"
        );
        rows.push(json!({"task_id":task.id(),"old_effective_status":value["effective_status"],"diagnostic":diagnostic,"source_mutated":false,"correction_executed":false}));
    }
    ensure!(!rows.is_empty(), "no matching source-bound reviews");
    atomic_json(
        &output,
        &json!({"schema":"public-readiness-replay/v1","scope":"source-bound diagnostic only; no new model or Lean claim","rows":rows}),
    )?;
    Ok(())
}

/// Continue only a saved compiler rejection, preserving its actual source/audit.
#[tokio::test]
#[ignore = "explicit real-model bounded compile repair of one saved diagnostic candidate"]
async fn targeted_saved_compile_repair_live() -> Result<()> {
    use crate::runtime::{
        circuit::{Circuit, Policy, atomic_json},
        llm::LlmClient,
    };
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_OUTPUT")?);
    let previous = std::path::PathBuf::from(std::env::var("NLSPEC_TARGETED_PREVIOUS")?);
    ensure!(!output.exists(), "fresh diagnostic repair output required");
    let tasks: Vec<PublicTask> = serde_json::from_slice(&std::fs::read(std::env::var(
        "NLSPEC_TARGETED_PUBLIC_TASKS",
    )?)?)?;
    ensure!(
        tasks.len() == 1,
        "one saved candidate per bounded diagnostic"
    );
    let task = &tasks[0];
    let saved_path = previous.join(format!("{}.json", task.id()));
    let saved_path = if saved_path.exists() {
        saved_path
    } else {
        previous.join(format!("{}-candidate.json", task.id()))
    };
    let saved: Value = serde_json::from_slice(&std::fs::read(saved_path)?)?;
    let candidate: Candidate = serde_json::from_value(saved["candidate"].clone())?;
    let paper_protocol = std::env::var("NLSPEC_TARGETED_PAPER").as_deref() == Ok("1");
    let library = crate::bridge::common::PromptLibrary::new(project);
    let prompts = Prompts {
        encoder: n(
            "Formalize the current public task, retaining its output obligations and any unresolved public choices.",
        ),
        generator: if paper_protocol {
            n(library.load("rust_bridge_experiment_manual")?)
        } else {
            n(
                "Generate a specification predicate over the supplied implementation using the public task.",
            )
        },
        decoder: if paper_protocol {
            n(library.load("rust_bridge_guidance")?)
        } else {
            n(
                "Preserve public obligations in the generated Lean specification and inspect connected output relations.",
            )
        },
    };
    let input = GenerationInput {
        task,
        prompts: &prompts,
        skills: &[],
    };
    let context = json_sha256(&(&input, &candidate.nlfp))?;
    let provenance = PublicAuditReceipt::load(
        &previous.join("lean-work"),
        task,
        &candidate,
        Some(&context),
    )?;
    std::fs::create_dir_all(&output)?;
    atomic_json(
        &output.join("lineage.json"),
        &json!({"previous_diagnostic":previous,"source_sha256":sha256(candidate.spec.as_str().as_bytes())?,"source_regenerated":false,"reason":"one compiler-repair diagnostic, no re-encoding or training","core_points_visible_to_repair":false}),
    )?;
    let circuit = Circuit::open(output.join("control"), Policy::default()).await?;
    let client =
        LlmClient::from_environment_with_limit(project, &output, "gpt-6-luna", circuit.clone(), 1)
            .await?;
    let runtime = Arc::new(Runtime::new(client.clone(), project, output.join("lean-work")).await?);
    provenance.save(&runtime.work, task, &candidate)?;
    let adapter = BridgeAdapter {
        fast: false,
        runtime: runtime.clone(),
    };
    let config = if paper_protocol {
        super::super::paper_bridge_config_for_scope("gpt-6-luna", "smoke")
    } else {
        super::super::bridge_config("gpt-6-luna", false)
    };
    let scope = Scope {
        config: &config,
        fold: 0,
        round: 0,
    };
    let result: Result<()> = tokio::time::timeout(std::time::Duration::from_secs(900), circuit.supervise(async {
        let rejected=adapter.compile(scope,task,&candidate).await?;
        ensure!(matches!(rejected,Evidence::Fail{..}),"saved candidate no longer has a definite compiler rejection; no repair authorized");
        atomic_json(&output.join("before-compilation.json"), &rejected)?;
        let feedback=Feedback{alignment:unknown("public-only compiler diagnostic; no private alignment"),compilation:rejected,computable:None,canonical:None};
        let repaired=adapter.repair(scope,GenerationInput{task,prompts:&prompts,skills:&[]},&candidate,&feedback).await?;
        let compilation=adapter.compile(scope,task,&repaired).await?;
        atomic_json(&output.join("repaired-candidate.json"), &json!({"candidate":repaired,"compilation":compilation}))?;
        let probes=match task.id(){
            "clever_0"=>vec![],
            "clever_57"=>vec![(Point{arguments:vec![json!([1,3,2])],output:json!(true)},false),(Point{arguments:vec![json!([1,3,2])],output:json!(false)},true),(Point{arguments:vec![json!([1,2,3])],output:json!(true)},true)],
            "clever_10"=>vec![(Point{arguments:vec![json!("ab")],output:json!("aba")},true),(Point{arguments:vec![json!("ab")],output:json!("abba")},false)],
            _=>anyhow::bail!("no registered post-repair public probes"),
        };
        let mut checked=Vec::new();
        for (point,expected) in probes {
            let outcome=runtime.point_truth_with_receipt(&support(task),repaired.spec.as_str(),&point,false).await?;
            let observed=outcome.proven.as_ref().map(|(truth,_)|*truth);
            checked.push(json!({"point":point,"expected_candidate_truth_from_public_reading":expected,"observed":observed,"receipt":outcome.audit_receipt,"status":match observed{Some(actual) if actual==expected=>"checked",Some(_)=>"disagreement",None=>"unknown"}}));
        }
        atomic_json(&output.join("diagnostic-observations.json"),&json!({"task_id":task.id(),"candidate":repaired,"compilation":compilation,"probes":checked,"full_accuracy_claim":false}))?;
        Ok(())
    })).await.unwrap_or_else(|_|Err(anyhow::anyhow!("bounded compile-repair diagnostic timed out")));
    let shutdown = runtime.shutdown_lean_repl().await;
    client.mark_interrupted().await?;
    atomic_json(
        &output.join("diagnostic-status.json"),
        &json!({"status":if result.is_ok(){"finished"}else{"stopped_error"},"error":result.as_ref().err().map(|e|format!("{e:#}")),"revision":REVISION,"model":"gpt-6-luna","new_encode_calls":0,"full_accuracy_claim":false,"circuit":circuit.state().await?}),
    )?;
    shutdown?;
    result
}

/// Saved real generated failure, independently rechecked; not a task score.
#[tokio::test]
#[ignore = "explicit real-model learning diagnostic on a saved compiler failure"]
async fn targeted_saved_failure_learning_live() -> Result<()> {
    use crate::runtime::{
        circuit::{Circuit, Policy, atomic_json},
        llm::LlmClient,
    };
    let project = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let output = std::path::PathBuf::from(std::env::var("NLSPEC_LEARNING_DIAGNOSTIC_OUTPUT")?);
    ensure!(!output.exists(), "fresh learning diagnostic required");
    let saved: Value = serde_json::from_slice(&std::fs::read(project.join(
        "runs/rust-native/bridge-stepwise-20261110-learning-v5/stage-checkpoints/compile--clever_60--fold-0--round-1--0eea61e1e4d6ddab--call-00000045.json"))?)?;
    let task: PublicTask = serde_json::from_value(saved["input"]["args"]["task"].clone())?;
    let candidate: Candidate = serde_json::from_value(saved["input"]["args"]["candidate"].clone())?;
    std::fs::create_dir_all(&output)?;
    let circuit = Circuit::open(output.join("control"), Policy::default()).await?;
    let client =
        LlmClient::from_environment_with_limit(project, &output, "gpt-6-luna", circuit.clone(), 1)
            .await?;
    let runtime = Arc::new(Runtime::new(client.clone(), project, output.join("lean-work")).await?);
    let adapter = BridgeAdapter {
        fast: false,
        runtime: runtime.clone(),
    };
    let config = super::super::bridge_config("gpt-6-luna", false);
    let scope = Scope {
        config: &config,
        fold: 0,
        round: 0,
    };
    let run = circuit.supervise(async {
        let check = runtime.check(&support(&task), candidate.spec.as_str(), &declaration_check(task.signature())?, false).await?;
        let feedback = Feedback { alignment: unknown("no reference evaluation in diagnostic"),
            compilation: compilation_evidence(check), computable: None, canonical: None };
        ensure!(matches!(feedback.compilation, Evidence::Fail { .. }), "saved failure no longer reproduces");
        let lesson = adapter.legacy_suggest_for_tests(scope, Phase::Library, &task, &candidate, &feedback).await?;
        let seed = super::super::common::PromptLibrary::new(project).load("rust_bridge_experiment_protocol")?;
        let bundle = Bundle { fold: 0, round: 0, training_ids: vec![task.id().to_owned()],
            prompts: Prompts { encoder: n(seed.clone()), generator: n(seed.clone()), decoder: n(seed) }, skills: vec![] };
        let record = TrainingRecord { task_id: task.id().to_owned(), candidate: Some(candidate.clone()),
            feedback: Some(feedback.clone()), suggestion: Some(lesson.clone()), error: None };
        let admitted = eligible_lessons(std::slice::from_ref(&record), &bundle).len();
        let aggregate = adapter.aggregate(scope, Phase::Library, &bundle, &[record]).await?;
        atomic_json(&output.join("result.json"), &json!({"revision":REVISION,"protocol":"saved real compiler failure learning diagnostic; no accuracy or transfer claim",
            "feedback":feedback,"lesson":lesson,"admitted_lessons":admitted,"aggregate":aggregate,"full_accuracy_claim":false}))?;
        Ok::<(), anyhow::Error>(())
    }).await;
    runtime.shutdown_lean_repl().await?;
    client.mark_interrupted().await?;
    atomic_json(
        &output.join("status.json"),
        &json!({"status":if run.is_ok(){"finished"}else{"failed"},"error":run.as_ref().err().map(|e|format!("{e:#}")),"circuit":circuit.state().await?}),
    )?;
    run
}
