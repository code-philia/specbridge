use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand};
use serde_json::{Value, json};
use specbridge_rs::bridge::{self, Config};
use std::path::{Path, PathBuf};

#[derive(Parser)]
#[command(name = "specbridge-rs", about = "Run the Rust SpecBridge workflow")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Validate a Bridge run configuration without starting an experiment.
    CheckConfig {
        #[arg(long)]
        config: PathBuf,
    },
    /// Run a fresh Bridge experiment; the output path in the config must be unused.
    Run {
        #[arg(long)]
        config: PathBuf,
    },
    /// Read the saved status and endpoint count of a run.
    Status {
        #[arg(long)]
        output: PathBuf,
    },
}

fn bridge_config(path: &Path) -> Result<Config> {
    let config = Config::load(path)?;
    ensure!(
        config.predefined
            && config.forward_only
            && config.profile == bridge::BridgeProfile::Improved
            && matches!(config.stage, bridge::WorkflowStage::Forward)
            && config.standard_evaluation.is_none()
            && config.source_endpoint_run.is_none()
            && config.checkpoint_evaluation_run.is_none(),
        "this SpecBridge command accepts predefined forward generation only"
    );
    Ok(config)
}

fn print_json(value: &Value) -> Result<()> {
    println!("{}", serde_json::to_string_pretty(value)?);
    Ok(())
}

fn status(output: &Path) -> Result<Value> {
    let state: Value = serde_json::from_slice(
        &std::fs::read(output.join("native-status.json"))
            .with_context(|| format!("missing native status in {}", output.display()))?,
    )?;
    let endpoints = output.join("bridge/fold");
    let mut endpoint_count = 0usize;
    if endpoints.is_dir() {
        for fold in std::fs::read_dir(&endpoints)? {
            let endpoint_dir = fold?.path().join("endpoint");
            if endpoint_dir.is_dir() {
                endpoint_count += std::fs::read_dir(endpoint_dir)?
                    .filter_map(|entry| entry.ok())
                    .filter(|entry| entry.path().extension().is_some_and(|e| e == "json"))
                    .count();
            }
        }
    }
    Ok(json!({
        "status": state["status"],
        "error": state["error"],
        "output": output,
        "endpoint_count": endpoint_count,
        "workflow_completed": state["workflow_completed"]
    }))
}

#[tokio::main]
async fn main() -> Result<()> {
    match Cli::parse().command {
        Command::CheckConfig { config } => {
            let config = bridge_config(&config)?;
            let type_check = config.type_check_report()?;
            print_json(&json!({
                "mode": "bridge",
                "output": config.output,
                "task_ids": config.task_ids,
                "forward_only": config.forward_only,
                "stage": config.stage,
                "prompt_profile": config.prompt_profile,
                "bundle_source": config.bundle_source,
                "training_folds": config.training_folds,
                "forward_folds": config.forward_folds,
                "predefined": config.predefined,
                "task_concurrency": config.task_concurrency,
                "llm_admission_concurrency": config.llm_admission_concurrency,
                "lean_concurrency": config.lean_concurrency
                ,"type_check": type_check
            }))
        }
        Command::Run { config } => {
            let validated = bridge_config(&config)?;
            let output = validated.output.clone();
            let report = bridge::run(&config).await?;
            print_json(&json!({
                "status": "finished",
                "output": output,
                "endpoint_count": report["bridge"]["endpoints"].as_array().map(Vec::len),
                "evaluation_count": report["bridge"]["evaluations"].as_array().map(Vec::len),
                "metrics": report["bridge"]["metrics"]
            }))
        }
        Command::Status { output } => print_json(&status(&output)?),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn status_counts_saved_endpoints_without_claiming_completion() {
        let root = std::env::temp_dir().join(format!(
            "specbridge-cli-status-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let endpoint = root.join("bridge/fold/0/endpoint");
        std::fs::create_dir_all(&endpoint).unwrap();
        std::fs::write(
            root.join("native-status.json"),
            r#"{"status":"stopped_error","error":"failed","workflow_completed":false}"#,
        )
        .unwrap();
        std::fs::write(endpoint.join("0.json"), "{}").unwrap();
        std::fs::write(endpoint.join("1.json"), "{}").unwrap();
        let value = status(&root).unwrap();
        assert_eq!(value["endpoint_count"], 2);
        assert_eq!(value["status"], "stopped_error");
        assert_eq!(value["workflow_completed"], false);
        std::fs::remove_dir_all(root).unwrap();
    }
}
