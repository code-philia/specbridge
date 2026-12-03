use super::*;

/// One real public review of the saved failing source, no re-encoding/generation.
#[tokio::test]
#[ignore = "explicit real-model saved-source admission check; one public review only"]
async fn targeted_saved_source_admission_live() -> Result<()> {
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
    ensure!(
        tasks.len() == 1 && !output.exists(),
        "one task and fresh diagnostic output required"
    );
    let task = &tasks[0];
    let saved: Value = serde_json::from_slice(&std::fs::read(
        previous.join(format!("{}.json", task.id())),
    )?)?;
    let candidate: Candidate = serde_json::from_value(saved["candidate"].clone())?;
    Runtime::safe_source(candidate.spec.as_str())?;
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
    let prompts = Prompts {
        encoder: n("Current public task."),
        generator: n("Current public specification."),
        decoder: n("Preserve public obligations."),
    };
    let result = tokio::time::timeout(std::time::Duration::from_secs(600),circuit.supervise(async {
        let observation = adapter.review_source(&GenerationInput{task,prompts:&prompts,skills:&[]},&candidate.nlfp,candidate.spec.as_str(),false).await?;
        let diagnostic = adapter.save_review_receipt((task,&candidate.nlfp),candidate.spec.as_str(),Some(&observation),None,false,None,false)?;
        let admitted = admit_reviewed_source(candidate.spec.clone(),Some(&diagnostic));
        let blocked = admitted.as_ref().err().is_some_and(|e|e.to_string().contains("candidate_incomplete"));
        atomic_json(&output.join("admission-observation.json"),&json!({"revision":REVISION,"previous_diagnostic":previous,"task_id":task.id(),"source_sha256":sha256(candidate.spec.as_str().as_bytes())?,"source":candidate.spec,"candidate_readiness":diagnostic,"admission_error":admitted.as_ref().err().map(|e|format!("{e:#}")),"blocked_incomplete":blocked,"repair_route":observation.repair_route,"new_encode_calls":0,"new_candidate_calls":0,"correction_executed":false,"full_semantics_fixed":false,"scope":"one real public review plus production final admission, no full method or private reference"}))?;
        ensure!(blocked,"saved vacuous source not blocked; preserve this failed diagnostic");
        Ok::<(),anyhow::Error>(())
    })).await.unwrap_or_else(|_|Err(anyhow::anyhow!("saved-source review diagnostic timeout")));
    let shutdown = runtime.shutdown_lean_repl().await;
    client.mark_interrupted().await?;
    atomic_json(
        &output.join("diagnostic-status.json"),
        &json!({"status":if result.is_ok(){"finished"}else{"stopped_error"},"error":result.as_ref().err().map(|e|format!("{e:#}")),"revision":REVISION,"model":"gpt-6-luna","full_accuracy_claim":false,"circuit":circuit.state().await?}),
    )?;
    shutdown?;
    result
}
