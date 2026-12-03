//! Production native adapters. This module never launches a Python workflow.
mod bridge;
#[cfg(test)]
mod bridge_stagewise;
mod canonical_python;
pub(crate) mod common;
mod lean_repl;
mod lifecycle;
pub use lean_repl::LeanServerClient;
mod standard_suite;
use crate::bridge::lifecycle::LifecycleGuard;
use crate::datasets::{
    RepositoryRoots, load_clever_canonical_python, load_improved_private_reference,
    load_original_private_reference, load_repository_manifest,
};
use crate::interop::TypeDesc;
use crate::method::{domain::PublicTask as BridgeTask, workflow};
use crate::runtime::{
    circuit::{Circuit, Policy, atomic_json, now_ms},
    llm::LlmClient,
};
use crate::types::Dataset;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};
#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum WorkflowStage {
    #[default]
    Legacy,
    Forward,
    Train,
    ForwardEvaluate,
    ForwardWithBundle,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum PromptProfile {
    #[default]
    Guidance,
    Predefined,
    Weak,
    Bundle,
}


#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    pub schema: String,
    pub repository: PathBuf,
    pub output: PathBuf,
    #[serde(default = "default_bridge_scope")]
    pub scope: String,
    #[serde(default)]
    pub stage: WorkflowStage,
    #[serde(default)]
    pub prompt_profile: PromptProfile,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bundle_source: Option<PathBuf>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rounds: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub training_folds: Option<Vec<usize>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forward_folds: Option<Vec<usize>>,
    #[serde(default, skip_serializing_if = "GuidanceArm::is_default")]
    pub guidance_arm: GuidanceArm,
    #[serde(default)]
    pub profile: BridgeProfile,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub predefined: bool,
    /// Generate predefined NLFP and Lean endpoints without fixed evaluation.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub forward_only: bool,
    /// Exact reference-proved fixed cases of each polarity for a predefined
    /// paper run. Other protocols retain their established denominators.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_positive: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed_negative: Option<usize>,
    /// Explicitly marks a non-paper exploratory run.  This is deliberately
    /// separate from the paper-shaped profile so its artifacts cannot be
    /// mistaken for paper metrics.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub exploratory: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub allow_partial_fixed: bool,
    /// Official StandardProgramTests Python-reference 20+20 evaluation export.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub standard_evaluation: Option<PathBuf>,
    /// Existing Bridge output whose endpoint JSON files will be evaluated directly.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_endpoint_run: Option<PathBuf>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checkpoint_evaluation_run: Option<PathBuf>,
    #[serde(default = "default_bridge_task_concurrency")]
    pub task_concurrency: usize,
    pub model: String,
    pub task_ids: Vec<String>,
    #[serde(default = "default_llm_concurrency")]
    pub llm_concurrency: usize,
    #[serde(default = "default_llm_admission_concurrency")]
    pub llm_admission_concurrency: usize,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub recover_rate_limits: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub fast: bool,
    pub lean_concurrency: usize,
    pub wall_seconds: u64,
    #[serde(skip)]
    pub config_path: Option<PathBuf>,
}
#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum BridgeProfile {
    #[default]
    Debug,
    Paper,
    Improved,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum GuidanceArm {
    Empty,
    Manual,
    #[default]
    Learned,
}

impl GuidanceArm {
    fn is_default(&self) -> bool {
        *self == Self::Learned
    }

    fn learns(self) -> bool {
        self == Self::Learned
    }

    fn seed(self, repository: &Path) -> Result<workflow::Prompts> {
        let library = common::PromptLibrary::new(repository);
        let empty = "No task guidance supplied.";
        let default = empty.to_owned();
        let generator = if self == Self::Manual {
            library.load("rust_bridge_experiment_manual")?
        } else {
            default.clone()
        };
        Ok(workflow::Prompts {
            encoder: bridge::n(default.clone()),
            generator: bridge::n(generator),
            decoder: bridge::n(default),
        })
    }
}

fn predefined_seed(config: &Config) -> Result<workflow::Prompts> {
    let library = common::PromptLibrary::new(&config.repository);
    let mut seed = config.guidance_arm.seed(&config.repository)?;
    seed.encoder = bridge::n(library.load("rust_nlfp_advisory")?);
    seed.generator = bridge::n(library.load("rust_bridge_experiment_manual")?);
    seed.decoder = bridge::n(library.load("rust_bridge_guidance")?);
    Ok(seed)
}

fn default_bridge_task_concurrency() -> usize {
    8
}
fn default_llm_concurrency() -> usize {
    32
}
fn default_llm_admission_concurrency() -> usize {
    32
}
fn default_bridge_scope() -> String {
    "smoke".into()
}
fn repository_roots(repository: &Path) -> RepositoryRoots {
    let bundled = repository.join("clever-dataset/instances");
    let improved = if bundled.is_dir() {
        bundled
    } else {
        repository.join("clever-improving/CleverDataset/ImprovedMickey")
    };
    RepositoryRoots::new(
        repository.join("clever/src/lean4/human_eval"),
        improved,
        repository.join("verina/datasets/verina"),
    )
}
impl Config {
    /// Offline task and fixed-case type report. Never calls a model or Lean.
    pub fn type_check_report(&self) -> Result<serde_json::Value> {
        let roots = repository_roots(&self.repository);
        let dataset = if self.profile == BridgeProfile::Paper {
            Dataset::Clever
        } else {
            Dataset::CleverImproved
        };
        let public = load_repository_manifest(&roots, dataset, &self.task_ids)?;
        let types = public
            .tasks
            .iter()
            .map(|task| Ok((task.id.clone(), task.type_desc()?)))
            .collect::<Result<Vec<_>>>()?;
        let mut report = json!({"task_types":types.iter().map(|(id,desc)|
            (id.clone(),serde_json::to_value(desc).expect("serializable type")))
            .collect::<BTreeMap<_,_>>()});
        if let Some(directory) = &self.standard_evaluation {
            let suites = standard_suite::load(directory, &types)?;
            let fixed = types.iter().enumerate().map(|(index,(id,_))| {
                let cases=&suites[&index].cases;
                (id.clone(),json!({"total":cases.len(),
                    "typed":cases.iter().filter(|case|matches!(case.validation,workflow::Evidence::Pass{..})).count(),
                    "unknown":cases.iter().filter(|case|matches!(case.validation,workflow::Evidence::Unknown{..})).count()}))
            }).collect::<BTreeMap<_,_>>();
            report["fixed_type_coverage"] = json!(fixed);
        }
        Ok(report)
    }
    fn validate_scheduling_and_scope(&self) -> Result<()> {
        ensure!(
            matches!(
                self.scope.as_str(),
                "smoke" | "subset" | "one_round" | "full" | "full_dataset"
            ),
            "scope must be smoke, subset (2..=20 tasks), one_round (20 tasks), full (20 tasks), or full_dataset (161 tasks)"
        );
        ensure!(
            (1..=32).contains(&self.task_concurrency),
            "Bridge task concurrency must be in 1..=32, separately from physical API admission"
        );
        // Paper profile uses the original CLEVER/reference and paper-shaped
        // metrics. `full_dataset` is publication scale; subset/one_round are
        // explicitly exploratory smoke scales.
        ensure!(
            self.profile == BridgeProfile::Debug || self.scope != "smoke",
            "paper Bridge profile requires an explicit non-smoke cohort"
        );
        ensure!(
            !self.allow_partial_fixed || self.exploratory,
            "allow_partial_fixed is reserved for explicitly exploratory or staged runs"
        );
        ensure!(
            !self.exploratory
                || (self.predefined && matches!(self.scope.as_str(), "subset" | "one_round"))
                || matches!(
                    self.stage,
                    WorkflowStage::Train
                        | WorkflowStage::ForwardEvaluate
                        | WorkflowStage::ForwardWithBundle
                ),
            "exploratory fixed preparation requires predefined subset, one_round, or an explicit staged workflow"
        );
        ensure!(
            !self.predefined || !self.fast,
            "predefined requires full scoring, without a guidance arm or shared fixed inputs"
        );
        ensure!(
            !self.forward_only || (self.predefined && self.standard_evaluation.is_none()),
            "forward-only requires predefined standalone Bridge without fixed inputs"
        );
        ensure!(
            !matches!(self.stage, WorkflowStage::ForwardWithBundle)
                || (self.prompt_profile == PromptProfile::Bundle && self.bundle_source.is_some()),
            "forward_with_bundle requires prompt_profile=bundle and bundle_source"
        );
        ensure!(
            !matches!(self.stage, WorkflowStage::Train)
                || self.prompt_profile == PromptProfile::Weak,
            "train stage requires weak prompt profile"
        );
        ensure!(
            !matches!(self.stage, WorkflowStage::Train) || self.rounds == Some(1),
            "train stage requires rounds=1 for the staged one-round protocol"
        );
        ensure!(
            self.rounds.is_none_or(|rounds| (1..=100).contains(&rounds)),
            "rounds must be in 1..=100 when provided"
        );
        let fold_count = if self.scope == "full_dataset" { 5 } else { 2 };
        ensure!(
            self.training_folds.as_ref().is_none_or(|folds| {
                !folds.is_empty() && folds.iter().all(|fold| *fold < fold_count)
            }),
            "training_folds must contain valid non-empty fold indices for the selected scope"
        );
        ensure!(
            self.forward_folds.as_ref().is_none_or(|folds| {
                !folds.is_empty() && folds.iter().all(|fold| *fold < fold_count)
            }),
            "forward_folds must contain valid non-empty fold indices for the selected scope"
        );
        ensure!(
            self.standard_evaluation.is_none()
                || ((self.predefined
                    || matches!(
                        self.stage,
                        WorkflowStage::ForwardEvaluate | WorkflowStage::ForwardWithBundle
                    )
                    || self.scope == "full")
                    && self.profile == BridgeProfile::Paper
                    && matches!(self.scope.as_str(), "subset" | "full" | "full_dataset")
                    && !self.allow_partial_fixed
                    && self.fixed_positive == Some(20)
                    && self.fixed_negative == Some(20)),
            "StandardProgramTests 20+20 requires paper Bridge with 20 tasks and strict fixed counts"
        );
        ensure!(
            (self.fixed_positive.is_none() && self.fixed_negative.is_none())
                || ((self.predefined || self.standard_evaluation.is_some())
                    && self.fixed_positive.is_some_and(|n| (1..=100).contains(&n))
                    && self.fixed_negative.is_some_and(|n| (1..=100).contains(&n))),
            "fixed case overrides require predefined or supplied paper Bridge and both counts in 1..=100"
        );
        let expected_bridge = if self.scope == "full_dataset" {
            161
        } else if self.scope == "subset" {
            ensure!(
                (2..=20).contains(&self.task_ids.len()),
                "subset scope requires 2..=20 explicitly listed Bridge tasks"
            );
            self.task_ids.len()
        } else {
            20
        };
        ensure!(
            self.task_ids.len() == expected_bridge,
            "expected {expected_bridge} Bridge tasks for selected scope"
        );
        let maximum_wall = if self.scope == "full_dataset" {
            // Full161 v63 exhausted 48h before its last fold completed. This
            // cap is setup/controller wall time only, not per-proof/API budget.
            345600
        } else {
            28800
        };
        ensure!(
            (60..=maximum_wall).contains(&self.wall_seconds),
            "wall bound for this scope must be 60..={maximum_wall} seconds"
        );
        Ok(())
    }
    fn denominators(&self) -> serde_json::Value {
        json!({
            "bridge_heldout": if self.scope != "smoke" { self.task_ids.len() } else { self.task_ids.len().div_ceil(2) },
        })
    }
    pub fn load(path: &Path) -> Result<Self> {
        let mut config: Self = serde_json::from_slice(&std::fs::read(path)?)?;
        config.config_path = Some(path.canonicalize()?);
        Self::from_typed(config)
    }
    pub(crate) fn from_typed(mut c: Self) -> Result<Self> {
        ensure!(c.schema == "specbridge-rs/v1", "unsupported native config");
        c.validate_scheduling_and_scope()?;
        ensure!(!c.model.trim().is_empty(), "model name must not be empty");
        ensure!(
            (1..=32).contains(&c.llm_admission_concurrency),
            "per-run LLM admission must be in 1..=32"
        );
        ensure!(
            (1..=32).contains(&c.llm_concurrency)
                && c.llm_admission_concurrency <= c.llm_concurrency
                && (1..=24).contains(&c.lean_concurrency),
            "native experiments use machine LLM hard32 / Lean1..=24 (per-run LLM admission may be lower)"
        );

        c.repository = c.repository.canonicalize()?;
        if c.output.is_relative() {
            c.output = c.repository.join(&c.output);
        }
        if let Some(source) = &mut c.source_endpoint_run {
            if source.is_relative() {
                *source = c.repository.join(&source);
            }
            ensure!(
                source.is_dir(),
                "source_endpoint_run must be an existing run directory"
            );
            ensure!(
                source != &c.output,
                "source_endpoint_run must differ from output"
            );
        }
        if let Some(checkpoint) = &mut c.checkpoint_evaluation_run {
            if checkpoint.is_relative() {
                *checkpoint = c.repository.join(&checkpoint);
            }
            ensure!(
                checkpoint.is_dir(),
                "checkpoint_evaluation_run must be an existing run directory"
            );
            ensure!(
                checkpoint != &c.output,
                "checkpoint_evaluation_run must differ from output"
            );
        }
        if let Some(directory) = &mut c.standard_evaluation {
            if directory.is_relative() {
                *directory = c.repository.join(&directory);
            }
            *directory = directory.canonicalize()?;
        }
        if let Some(source) = &mut c.bundle_source {
            if source.is_relative() {
                *source = c.repository.join(&source);
            }
            *source = source.canonicalize()?;
            ensure!(source.is_file(), "bundle_source must be a file");
        }
        let roots = repository_roots(&c.repository);
        if c.scope == "full_dataset" {
            let canonical = discover_improved_ids(&roots.clever_improved)?;
            let requested: std::collections::BTreeSet<_> = c.task_ids.iter().cloned().collect();
            ensure!(
                canonical.len() == 161
                    && requested.len() == 161
                    && requested == canonical.into_iter().collect(),
                "full_dataset requires every canonical Improved task exactly once; no sampled/replacement cohort"
            );
        }
        let dataset = if c.profile == BridgeProfile::Paper {
            Dataset::Clever
        } else {
            Dataset::CleverImproved
        };
        let manifest = load_repository_manifest(&roots, dataset, &c.task_ids)?;
        let task_types = manifest
            .tasks
            .iter()
            .map(|task| Ok((task.id.clone(), task.type_desc()?)))
            .collect::<Result<Vec<_>>>()?;
        if let Some(directory) = &c.standard_evaluation {
            standard_suite::load(directory, &task_types)?;
        }
        Ok(c)
    }
}
fn discover_improved_ids(directory: &Path) -> Result<Vec<String>> {
    let mut ids = Vec::new();
    for entry in std::fs::read_dir(directory)? {
        let entry = entry?;
        let name = entry.file_name();
        let name = name.to_string_lossy();
        let number = name.strip_prefix("Problem").and_then(|n| n.strip_suffix(".lean"))
            .or_else(|| name.strip_prefix("clever_").and_then(|n| n.strip_suffix(".json")))
            .and_then(|n| n.parse::<u16>().ok());
        if let Some(number) = number {
            ids.push(number);
        }
    }
    ids.sort_unstable();
    ensure!(
        !ids.is_empty() && ids.windows(2).all(|w| w[0] != w[1]),
        "missing or duplicate canonical Improved task files"
    );
    Ok(ids.into_iter().map(|n| format!("clever_{n}")).collect())
}
fn bridge_task(task: &crate::types::PublicTask) -> Result<BridgeTask> {
    task.type_desc()?;
    BridgeTask::new(
        &task.id,
        &task.natural_language,
        &task.signature,
        task.support_definitions
            .iter()
            .map(|s| bridge::n(s.clone()))
            .collect(),
    )
}
#[cfg(test)]
fn bridge_config(model: &str, full: bool) -> workflow::Config {
    bridge_config_for_scope(model, if full { "full" } else { "smoke" })
}
fn paper_bridge_config_for_scope(model: &str, scope: &str) -> workflow::Config {
    let mut config = bridge_config_for_scope(model, scope);
    config.dataset = bridge::n("clever");
    config.paper_protocol = true;
    config.shuffle_seed = 0;
    let paper_cases = scope == "full_dataset";
    config.fixed_positive = if paper_cases { 10 } else { 1 };
    config.fixed_negative = if paper_cases { 10 } else { 1 };
    config.training_positive = if paper_cases { 10 } else { 1 };
    config.training_negative = if paper_cases { 10 } else { 1 };
    // Deployment in the paper uses only Lean compilation feedback for repair.
    // Fresh public testcase generation would require the private canonical
    // program and must not enter the held-out forward path.
    config.budgets.testcase_repairs = 0;
    config.allow_partial_fixed = false;
    config
}

fn bridge_config_for_profile(model: &str, scope: &str, profile: BridgeProfile) -> workflow::Config {
    match profile {
        BridgeProfile::Debug | BridgeProfile::Improved => bridge_config_for_scope(model, scope),
        BridgeProfile::Paper => paper_bridge_config_for_scope(model, scope),
    }
}

fn bridge_config_for_scope(model: &str, scope: &str) -> workflow::Config {
    workflow::Config {
        schema: bridge::n(workflow::SCHEMA),
        dataset: bridge::n("clever_improved"),
        source_revision: bridge::n("unverified-local-files"),
        model: bridge::n(model),
        prover_model: bridge::n(model),
        adapter_revision: bridge::n(bridge::REVISION),
        condition: workflow::Condition::Full,
        paper_protocol: false,
        folds: if scope == "full_dataset" { 5 } else { 2 },
        rounds: if matches!(scope, "smoke" | "subset" | "one_round") {
            1
        } else {
            5
        },
        only_folds: if scope == "smoke" {
            Some(vec![0])
        } else {
            None
        },
        shuffle_seed: 2,
        few_shot_count: 2,
        fixed_positive: 1,
        fixed_negative: 1,
        training_positive: 1,
        training_negative: 1,
        allow_partial_fixed: true,
        skip_fixed_preparation: false,
        budgets: workflow::Budgets {
            proof_timeout_seconds: 180,
            request_timeout_seconds: 300,
            fixed_preparation_attempts: 3,
            ..Default::default()
        },
    }
}
/// Compile-time adapter identity; a run config cannot override it.
pub(crate) fn adapter_revision() -> &'static str {
    bridge::REVISION
}

fn sha256_file(path: &Path) -> Result<String> {
    let bytes = std::fs::read(path)
        .with_context(|| format!("cannot read provenance file {}", path.display()))?;
    Ok(sha256_bytes(&bytes))
}

fn sha256_bytes(bytes: &[u8]) -> String {
    ring::digest::digest(&ring::digest::SHA256, bytes)
        .as_ref()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn provenance(config: &Config) -> Result<serde_json::Value> {
    let binary = std::env::current_exe()?.canonicalize()?;
    let prompts = common::PromptLibrary::new(&config.repository);
    let prompt = prompts.path("rust_bridge_experiment_protocol")?;
    let mut shared_prompt_hashes = BTreeMap::new();
    for (name, _) in common::PROMPTS {
        shared_prompt_hashes.insert(*name, sha256_file(&prompts.path(name)?)?);
    }
    Ok(json!({
        "repository": config.repository,
        "config": config.config_path,
        "config_sha256": config.config_path.as_deref().map(sha256_file).transpose()?,
        "binary": binary,
        "binary_sha256": sha256_file(&binary)?,
        "adapter_revision": adapter_revision(),
        "prompt": prompt,
        "prompt_sha256": sha256_file(&prompt)?,
        "shared_prompt_hashes": shared_prompt_hashes,
        "model_requested": config.model,
        "bridge_task_ids": config.task_ids,
        "scope": config.scope,
        "recover_rate_limits": config.recover_rate_limits,
        "fast": config.fast,
        "guidance_arm": config.guidance_arm,
        "prompt_profile": config.prompt_profile,
        "stage": config.stage,
        "bundle_source": config.bundle_source,
        "rounds": config.rounds,
        "training_folds": config.training_folds,
        "forward_folds": config.forward_folds,
        "profile": config.profile,
        "mode": "bridge"
    }))
}

fn status_base(config: &Config, started_ms: u128, status: &str) -> Result<serde_json::Value> {
    Ok(json!({
        "status": status,
        "backend": "rust-native",
        "started_ms": started_ms,
        "pid": std::process::id(),
        "llm_hard_limit": 32,
        "llm_admission_limit": config.llm_admission_concurrency,
        "lean_global_limit": config.lean_concurrency,
        "scope": config.scope,
        "task_concurrency": config.task_concurrency,
        "forward_only": config.forward_only,
        "exploratory": config.exploratory,
        "allow_partial_fixed": method_config(config).allow_partial_fixed,
        "denominators": config.denominators(),
        "provenance": provenance(config)?
    }))
}

pub(crate) fn method_config(config: &Config) -> workflow::Config {
    let mut paper = bridge_config_for_profile(&config.model, &config.scope, config.profile);
    if let Some(rounds) = config.rounds {
        paper.rounds = rounds;
    }
    if let Some(folds) = &config.training_folds {
        paper.only_folds = Some(folds.clone());
    }
    if matches!(config.stage, WorkflowStage::Train) {
        paper.skip_fixed_preparation = true;
    }

    if config.exploratory {
        paper.allow_partial_fixed = config.allow_partial_fixed;
    }
    if matches!(
        config.stage,
        WorkflowStage::Forward | WorkflowStage::ForwardEvaluate | WorkflowStage::ForwardWithBundle
    ) {
        paper.condition = workflow::Condition::Predefined;
        if let Some(folds) = &config.forward_folds {
            paper.only_folds = Some(folds.clone());
        }
    }
    if matches!(
        config.prompt_profile,
        PromptProfile::Predefined | PromptProfile::Bundle
    ) {
        paper.condition = workflow::Condition::Predefined;
    }
    if let (Some(positive), Some(negative)) = (config.fixed_positive, config.fixed_negative) {
        paper.fixed_positive = positive;
        paper.fixed_negative = negative;
    }
    paper
}

fn load_existing_endpoint_source(
    root: &Path,
    task_ids: &[String],
    folds: usize,
) -> Result<(
    serde_json::Value,
    BTreeMap<usize, workflow::Endpoint>,
    BTreeMap<usize, workflow::Bundle>,
)> {
    let identity_artifact: workflow::StoredArtifact = serde_json::from_slice(
        &std::fs::read(root.join("bridge/identity.json"))
            .with_context(|| format!("missing source identity in {}", root.display()))?,
    )?;
    let source_identity = identity_artifact.payload;
    ensure!(
        source_identity["schema"] == workflow::SCHEMA,
        "source endpoint run has an unsupported workflow schema"
    );
    let source_tasks = source_identity["tasks"]
        .as_array()
        .context("source identity has no task provenance")?;
    let source_ids = source_tasks
        .iter()
        .map(|task| task["public"]["id"].as_str().unwrap_or_default().to_owned())
        .collect::<Vec<_>>();
    ensure!(
        source_ids == task_ids,
        "source endpoint task provenance does not match config"
    );

    let mut endpoints = BTreeMap::new();
    for fold in 0..folds {
        let fold_root = root.join(format!("bridge/fold/{fold}"));
        let artifact: workflow::StoredArtifact = serde_json::from_slice(
            &std::fs::read(fold_root.join("final_bundle.json"))
                .with_context(|| format!("missing source final bundle for fold {fold}"))?,
        )?;
        ensure!(
            artifact.binding.identity == source_identity,
            "source final bundle binding mismatch for fold {fold}"
        );
        let bundle: workflow::Bundle = serde_json::from_value(artifact.payload)?;
        ensure!(bundle.fold == fold, "source bundle fold mismatch");
        bundles_insert(&mut endpoints, &fold_root, &source_identity)?;
    }
    let mut bundles = BTreeMap::new();
    for fold in 0..folds {
        let artifact: workflow::StoredArtifact = serde_json::from_slice(&std::fs::read(
            root.join(format!("bridge/fold/{fold}/final_bundle.json")),
        )?)?;
        bundles.insert(fold, serde_json::from_value(artifact.payload)?);
    }
    ensure!(
        endpoints.len() <= task_ids.len(),
        "source has duplicate endpoint indices"
    );
    Ok((source_identity, endpoints, bundles))
}

fn load_existing_evaluation_checkpoint(
    root: &Path,
    task_ids: &[String],
    folds: usize,
) -> Result<BTreeMap<usize, workflow::EvaluationRecord>> {
    let mut records = BTreeMap::new();
    for fold in 0..folds {
        let directory = root.join(format!("bridge/fold/{fold}/evaluation"));
        if !directory.is_dir() {
            continue;
        }
        for entry in std::fs::read_dir(directory)? {
            let path = entry?.path();
            if path.extension().is_none_or(|e| e != "json") {
                continue;
            }
            let index: usize = path
                .file_stem()
                .context("evaluation filename has no index")?
                .to_string_lossy()
                .parse()?;
            ensure!(
                index < task_ids.len(),
                "checkpoint evaluation index out of range"
            );
            let artifact: workflow::StoredArtifact =
                serde_json::from_slice(&std::fs::read(&path)?)?;
            let record: workflow::EvaluationRecord = serde_json::from_value(artifact.payload)?;
            ensure!(
                record.fold == fold && record.task_id == task_ids[index],
                "checkpoint evaluation task/fold mismatch"
            );
            records.insert(index, record);
        }
    }
    Ok(records)
}

fn bundles_insert(
    endpoints: &mut BTreeMap<usize, workflow::Endpoint>,
    fold_root: &Path,
    source_identity: &serde_json::Value,
) -> Result<()> {
    let endpoint_dir = fold_root.join("endpoint");
    if !endpoint_dir.is_dir() {
        return Ok(());
    }
    for entry in std::fs::read_dir(endpoint_dir)? {
        let path = entry?.path();
        if path.extension().is_none_or(|extension| extension != "json") {
            continue;
        }
        let index: usize = path
            .file_stem()
            .context("endpoint filename has no index")?
            .to_string_lossy()
            .parse()
            .with_context(|| format!("invalid endpoint filename {}", path.display()))?;
        let artifact: workflow::StoredArtifact = serde_json::from_slice(&std::fs::read(&path)?)?;
        ensure!(
            artifact.binding.identity == *source_identity,
            "source endpoint binding mismatch: {}",
            path.display()
        );
        let endpoint: workflow::Endpoint = serde_json::from_value(artifact.payload)?;
        ensure!(
            endpoint.fold
                == fold_root
                    .file_name()
                    .and_then(|name| name.to_str())
                    .unwrap_or_default()
                    .parse::<usize>()?,
            "source endpoint fold mismatch"
        );
        ensure!(
            endpoints.insert(index, endpoint).is_none(),
            "duplicate source endpoint index {index}"
        );
    }
    Ok(())
}

async fn run_bridge(
    config: &Config,
    runtime: Arc<common::Runtime>,
    roots: &RepositoryRoots,
) -> Result<serde_json::Value> {
    let dataset = if config.profile == BridgeProfile::Paper {
        Dataset::Clever
    } else {
        Dataset::CleverImproved
    };
    let public = load_repository_manifest(roots, dataset, &config.task_ids)?;
    let task_types = public
        .tasks
        .iter()
        .map(|task| Ok((task.id.clone(), task.type_desc()?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    persist_task_types(&config.output.join("task-types.json"), &task_types)?;
    let mut tasks = vec![];
    for task in public.tasks {
        let reference = if config.profile == BridgeProfile::Paper {
            load_original_private_reference(roots, &task.id)?
        } else {
            load_improved_private_reference(roots, &task.id)?
        };
        let canonical_python = load_clever_canonical_python(roots, &task.id)?;
        let reference_revision = sha256_bytes(
            format!(
                "{}\n{}",
                reference,
                canonical_python.as_deref().unwrap_or("")
            )
            .as_bytes(),
        );
        tasks.push(workflow::Task {
            public: bridge_task(&task)?,
            reference: workflow::Reference::new(
                bridge::n(reference_revision),
                bridge::n(reference),
                canonical_python.map(bridge::n),
            ),
        });
    }
    let mut seed = match config.prompt_profile {
        PromptProfile::Predefined => predefined_seed(config)?,
        PromptProfile::Weak => GuidanceArm::Empty.seed(&config.repository)?,
        _ => config.guidance_arm.seed(&config.repository)?,
    };
    if matches!(config.prompt_profile, PromptProfile::Bundle) {
        ensure!(
            config.bundle_source.is_some(),
            "bundle prompt profile requires bundle_source"
        );
    }
    if config.predefined && matches!(config.prompt_profile, PromptProfile::Guidance) {
        seed.generator = bridge::n(
            common::PromptLibrary::new(&config.repository).load("rust_bridge_experiment_manual")?,
        );
        seed.decoder =
            bridge::n(common::PromptLibrary::new(&config.repository).load("rust_bridge_guidance")?);
        seed.encoder =
            bridge::n(common::PromptLibrary::new(&config.repository).load("rust_nlfp_advisory")?);
    }
    let bundle = if let Some(source) = &config.bundle_source {
        let artifact: serde_json::Value = serde_json::from_slice(&std::fs::read(source)?)
            .with_context(|| format!("invalid bundle artifact {}", source.display()))?;
        let payload = artifact.get("payload").cloned().unwrap_or(artifact);
        Some(serde_json::from_value::<workflow::Bundle>(payload)?)
    } else {
        None
    };
    if matches!(config.prompt_profile, PromptProfile::Bundle) {
        ensure!(
            bundle.is_some(),
            "bundle prompt profile requires a readable bundle"
        );
    }
    let controller = if let Some(bundle) = bundle {
        workflow::Controller::new(method_config(config), tasks, seed)?
            .with_imported_bundle(bundle)?
    } else {
        workflow::Controller::new(method_config(config), tasks, seed)?
    };
    atomic_json(
        &config.output.join("bridge-partitions.json"),
        &controller.partitions(),
    )?;
    let (_lease, store) = workflow::FileStore::acquire(config.output.join("bridge")).await?;
    let adapter = bridge::BridgeAdapter {
        runtime,
        fast: config.fast,
    };
    let steps = [
        workflow::Step::Train,
        workflow::Step::Forward,
        workflow::Step::Evaluate,
        workflow::Step::Metrics,
    ];
    let steps = match config.stage {
        WorkflowStage::Forward | WorkflowStage::ForwardWithBundle => &[workflow::Step::Forward][..],
        WorkflowStage::Train => &[workflow::Step::Train][..],
        WorkflowStage::ForwardEvaluate => &[
            workflow::Step::Forward,
            workflow::Step::Evaluate,
            workflow::Step::Metrics,
        ][..],
        WorkflowStage::Legacy => {
            if config.forward_only {
                &steps[1..2]
            } else if config.predefined {
                &steps[1..]
            } else {
                &steps[..]
            }
        }
    };
    let report = if let Some(source) = &config.source_endpoint_run {
        let directory = config
            .standard_evaluation
            .as_ref()
            .context("evaluate_existing requires standard_evaluation")?;
        let ordered_types = config
            .task_ids
            .iter()
            .map(|id| {
                Ok((
                    id.clone(),
                    task_types.get(id).context("missing task type")?.clone(),
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let fixed = standard_suite::load(directory, &ordered_types)?;
        let (source_identity, endpoints, bundles) =
            load_existing_endpoint_source(source, &config.task_ids, controller.fold_count())?;
        let checkpoint = if let Some(checkpoint) = &config.checkpoint_evaluation_run {
            load_existing_evaluation_checkpoint(
                checkpoint,
                &config.task_ids,
                controller.fold_count(),
            )?
        } else {
            BTreeMap::new()
        };
        controller
            .evaluate_existing(
                &adapter,
                &store,
                source_identity,
                &endpoints,
                &bundles,
                &fixed,
                &checkpoint,
            )
            .await?
    } else if let Some(directory) = &config.standard_evaluation {
        let ordered_types = config
            .task_ids
            .iter()
            .map(|id| {
                Ok((
                    id.clone(),
                    task_types.get(id).context("missing task type")?.clone(),
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let fixed = standard_suite::load(directory, &ordered_types)?;
        controller
            .run_with_fixed_inputs(&adapter, &adapter, &store, steps, false, &fixed)
            .await?
    } else {
        controller
            .run(&adapter, &adapter, &store, steps, false)
            .await?
    };
    let report_value = serde_json::to_value(&report)?;
    if !report.bundles.is_empty() {
        atomic_json(
            &config.output.join("bridge/exported-bundles.json"),
            &report.bundles,
        )?;
        if let Some(bundle) = report.bundles.iter().find(|bundle| bundle.fold == 0) {
            atomic_json(
                &config
                    .output
                    .join("bridge/fold/0/exported-final-bundle.json"),
                bundle,
            )?;
        }
    }
    let mut report = report_value;
    if config.exploratory {
        report["exploratory"] = json!(true);
        report["paper_metrics_eligible"] = json!(false);
    }
    Ok(report)
}

fn persist_task_types(path: &Path, task_types: &BTreeMap<String, TypeDesc>) -> Result<()> {
    if path.exists() {
        let previous: BTreeMap<String, TypeDesc> = serde_json::from_slice(&std::fs::read(path)?)?;
        ensure!(
            previous == *task_types,
            "saved task types differ from the current public signatures"
        );
    } else {
        atomic_json(path, task_types)?;
    }
    Ok(())
}
async fn shutdown_signal() {
    #[cfg(unix)]
    {
        if let Ok(mut terminate) =
            tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())
        {
            tokio::select! { _=tokio::signal::ctrl_c()=>{}, _=terminate.recv()=>{} }
            return;
        }
    }
    let _ = tokio::signal::ctrl_c().await;
}

pub async fn run(path: &Path) -> Result<serde_json::Value> {
    let config = Config::load(path)?;
    let output = config.output.clone();
    let existed = output.exists();
    let result = run_config(config).await;
    if let Err(ref error) = result {
        let path = output.join("native-status.json");
        if !existed && path.is_file() {
            let mut state: serde_json::Value =
                serde_json::from_slice(&tokio::fs::read(&path).await?)?;
            if state["status"] == "initializing" || state["status"] == "running" {
                state["status"] = json!("stopped_error");
                state["error"] = json!(format!("{error:#}"));
                state["ended_ms"] = json!(now_ms());
                state["workflow_completed"] = json!(false);
                state["automatic_retry"] = json!(false);
                atomic_json(&path, &state)?;
            }
        }
    }
    result
}
/// A single process may own only one native runtime, including initialization.
pub(crate) struct NativeOwner;
static NATIVE_ACTIVE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
impl NativeOwner {
    pub(crate) fn acquire() -> Result<Self> {
        ensure!(
            NATIVE_ACTIVE
                .compare_exchange(
                    false,
                    true,
                    std::sync::atomic::Ordering::AcqRel,
                    std::sync::atomic::Ordering::Acquire
                )
                .is_ok(),
            "another native lifecycle is active in this process"
        );
        Ok(Self)
    }
}
impl Drop for NativeOwner {
    fn drop(&mut self) {
        NATIVE_ACTIVE.store(false, std::sync::atomic::Ordering::Release);
    }
}

pub(crate) async fn run_config(config: Config) -> Result<serde_json::Value> {
    let owner = NativeOwner::acquire()?;
    lifecycle(config, &owner).await
}

async fn lifecycle(config: Config, _owner: &NativeOwner) -> Result<serde_json::Value> {
    ensure!(
        !config.output.exists(),
        "fresh native output required; no overwrite/reset"
    );
    let started_ms = now_ms();
    let deadline = started_ms + u128::from(config.wall_seconds) * 1000;
    tokio::fs::create_dir_all(&config.output).await?;
    let mut lifecycle_guard = LifecycleGuard::create(&config.repository, &config.output)?;
    lifecycle_guard.phase("initializing")?;
    atomic_json(&config.output.join("native-config.json"), &config)?;
    let mut initial = status_base(&config, started_ms, "initializing")?;
    initial["limitations"] = json!([
        "initial native adapter; not certified byte-for-byte Python method parity",
        "improved dataset has no Python canonical oracle in native adapter",
        "independent point tests require reference proofs; missing labels remain UNKNOWN"
    ]);
    atomic_json(&config.output.join("native-status.json"), &initial)?;
    let circuit = Circuit::open(config.output.join("control"), Policy::default()).await?;
    let client = LlmClient::from_environment_with_limit(
        &config.repository,
        &config.output,
        &config.model,
        circuit.clone(),
        config.llm_admission_concurrency,
    )
    .await?
    .with_rate_limit_recovery(config.recover_rate_limits);
    let initialized = lifecycle_guard
        .supervise(async {
            tokio::select! { biased;
                _ = shutdown_signal() => Err(anyhow::anyhow!("user_interrupted")),
                result = tokio::time::timeout(
                    Duration::from_millis(u64::try_from(deadline.saturating_sub(now_ms())).unwrap_or(u64::MAX)),
                    circuit.supervise(common::Runtime::new_with_guidance_and_lean_concurrency(client.clone(), &config.repository, config.output.join("lean-work"), config.guidance_arm, config.fast, config.lean_concurrency))
                ) => match result { Ok(result) => result, Err(_) => Err(anyhow::anyhow!("native experiment wall deadline during initialization")) },
            }
        })
        .await;
    let runtime =
        match initialized {
            Ok(runtime) => Arc::new(runtime),
            Err(error) => {
                let output_observable = lifecycle_guard.check().is_ok();
                if output_observable {
                    client.mark_interrupted().await?;
                }
                lifecycle_guard.terminal(
                if output_observable { "stopped_error" } else { "cancelled_output_lost" },
                Some(&error.to_string()),
                output_observable,
                if output_observable {
                    json!({"source":"child-physical-calls","usage_exact":false})
                } else {
                    json!({"source":"external-supervisor","unknown_usage":true,"usage_exact":false})
                },
            )?;
                return Err(error);
            }
        };
    let roots = repository_roots(&config.repository);
    let ready_ms = now_ms();
    lifecycle_guard.phase("running")?;
    let mut running = status_base(&config, started_ms, "running")?;
    running["ready_ms"] = json!(ready_ms);
    running["llm_effective_limit"] = json!(crate::runtime::gate::effective_llm_limit(Some(
        config.llm_admission_concurrency
    ))?);
    running["circuit"] = json!(circuit.path());
    running["canonical_python_oracle"] = json!("unavailable; explicitly retained UNKNOWN");
    atomic_json(&config.output.join("native-status.json"), &running)?;
    let work = async {
        let bridge = run_bridge(&config, runtime.clone(), &roots).await;
        let result = json!({"bridge":bridge.as_ref().map(|v| v.clone()).unwrap_or_else(|e| json!({"error":format!("{e:#}")}))});
        atomic_json(&config.output.join("native-results.json"), &result)?;
        bridge?;
        Ok(result)
    };
    let result = lifecycle_guard
        .supervise(async {
            tokio::select! { biased;
                _=shutdown_signal()=>Err(anyhow::anyhow!("user_interrupted")),
                result=tokio::time::timeout(Duration::from_millis(u64::try_from(deadline.saturating_sub(now_ms())).unwrap_or(u64::MAX)),circuit.supervise(work))=>match result{Ok(v)=>v,Err(_)=>Err(anyhow::anyhow!("native experiment wall deadline"))}
            }
        })
        .await;
    let result = match runtime.shutdown_lean_repl().await {
        Ok(()) => result,
        Err(error) if result.is_ok() => Err(error),
        Err(_) => result,
    };
    let output_observable = lifecycle_guard.check().is_ok();
    if output_observable {
        client.mark_interrupted().await?;
    }
    // ProcessHandle cancellation sends kill+reap to native supervisors before
    // runtime shutdown. No new API or Lean work is admitted during this drain.
    tokio::time::sleep(Duration::from_secs(2)).await;
    let state = if output_observable {
        serde_json::to_value(circuit.state().await?)?
    } else {
        json!({"status":"unavailable","reason":"output_root_lost","latched":false})
    };
    let status = if state["latched"] == true {
        "paused_api_circuit_open"
    } else if !output_observable {
        "cancelled_output_lost"
    } else if result.is_ok() {
        "controllers_finished"
    } else {
        "stopped_error"
    };
    let ended_ms = now_ms();
    lifecycle_guard.terminal(
        status,
        result.as_ref().err().map(|e| format!("{e:#}")).as_deref(),
        output_observable,
        if output_observable {
            json!({"source":"child-physical-calls","usage_exact":false})
        } else {
            json!({"source":"external-supervisor","unknown_usage":true,"usage_exact":false})
        },
    )?;
    let workflow_success = result.is_ok() && output_observable && status == "controllers_finished";
    let mut report = status_base(&config, started_ms, status)?;
    report["ready_ms"] = json!(ready_ms);
    report["ended_ms"] = json!(ended_ms);
    report["wall_seconds"] = json!((ended_ms - started_ms) as f64 / 1000.0);
    report["initialization_seconds"] = json!((ready_ms - started_ms) as f64 / 1000.0);
    report["llm_effective_limit"] = json!(crate::runtime::gate::effective_llm_limit(Some(
        config.llm_admission_concurrency
    ))?);
    report["circuit"] = state;
    report["cooldown_seconds"] = json!(if status == "paused_api_circuit_open" {
        300
    } else {
        0
    });
    report["not_before_ms"] = json!(if status == "paused_api_circuit_open" {
        Some(now_ms() + 300000)
    } else {
        None::<u128>
    });
    report["automatic_retry"] = json!(false);
    report["workflow_completed"] = json!(workflow_success);
    report["workflow_success"] = json!(Some(workflow_success));
    report["error"] = json!(result.as_ref().err().map(|e| format!("{e:#}")));
    atomic_json(&config.output.join("native-status.json"), &report)?;
    result.map(|_| report)
}

#[cfg(test)]
mod status_tests {
    use super::*;
    #[test]
    fn default_forward_loads_packaged_nlfp_and_lean_guidance() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut config: Config = serde_json::from_value(json!({
            "schema": "specbridge-rs/v1", "repository": ".", "output": "runs/test-prompts",
            "model": "gpt-6-luna", "task_ids": ["clever_0", "clever_1"],
            "scope": "subset", "profile": "improved", "stage": "forward",
            "prompt_profile": "predefined", "predefined": true, "forward_only": true,
            "lean_concurrency": 3, "wall_seconds": 28800
        }))?;
        config.repository = root.canonicalize()?;
        let prompts = predefined_seed(&config)?;
        assert!(prompts.encoder.as_str().contains("Signature, Definitions, Relation, Boundaries, and Scaffold"));
        assert!(prompts.generator.as_str().contains("CLEVER Improved Lean specification design playbook"));
        assert!(prompts.decoder.as_str().contains("Decode the five paper NLFP modules"));
        for text in [prompts.encoder.as_str(), prompts.generator.as_str(), prompts.decoder.as_str()] {
            assert!(!text.contains("## clever_"));
        }
        Ok(())
    }
    #[test]
    fn subset_preflight_rejects_folds_that_only_exist_in_full_dataset() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut config: Config = serde_json::from_slice(&std::fs::read(
            root.join("specbridge-rs/configs/strong-v2-failed5-forward-20261203-v3.json"),
        )?)?;
        assert!(config.validate_scheduling_and_scope().is_ok());
        config.forward_folds = Some(vec![0, 1, 2]);
        assert!(config.validate_scheduling_and_scope().is_err());
        config.forward_folds = Some(vec![0, 1]);
        config.training_folds = Some(vec![2]);
        assert!(config.validate_scheduling_and_scope().is_err());
        Ok(())
    }
    #[test]
    fn main_twenty_uses_existing_typed_forty_cases_without_fixed_generation() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut config: Config = serde_json::from_slice(&std::fs::read(
            root.join("specbridge-rs/configs/main20-20261127-v1.json"),
        )?)?;
        config.repository = root.canonicalize()?;
        let config = Config::from_typed(config)?;
        let method = method_config(&config);
        assert_eq!(method.condition, workflow::Condition::Full);
        assert_eq!((method.fixed_positive, method.fixed_negative), (20, 20));
        assert_eq!(
            config.type_check_report()?["fixed_type_coverage"]["clever_2"]["unknown"],
            40
        );
        let mut invalid = config;
        invalid.scope = "subset".into();
        assert!(invalid.validate_scheduling_and_scope().is_err());
        Ok(())
    }
    #[test]
    fn saved_task_type_identity_cannot_change_on_reload() -> Result<()> {
        let path = std::env::temp_dir().join(format!(
            "specbridge-task-types-{}-{}.json",
            std::process::id(),
            now_ms()
        ));
        let mut original = BTreeMap::new();
        original.insert(
            "clever_0".to_owned(),
            TypeDesc::from_value_types(
                vec![crate::interop::ValueType::Int],
                crate::interop::ValueType::Bool,
            )?,
        );
        persist_task_types(&path, &original)?;
        persist_task_types(&path, &original)?;
        let mut changed = original.clone();
        changed.insert(
            "clever_0".to_owned(),
            TypeDesc::from_value_types(
                vec![crate::interop::ValueType::Int],
                crate::interop::ValueType::Nat,
            )?,
        );
        assert!(persist_task_types(&path, &changed).is_err());
        assert_eq!(
            serde_json::from_slice::<BTreeMap<String, TypeDesc>>(&std::fs::read(&path)?)?,
            original
        );
        std::fs::remove_file(path)?;
        Ok(())
    }
    fn scope_fixture() -> Config {
        serde_json::from_value(json!({
            "schema":"specbridge-rs/v1", "repository":".", "output":"unused",
            "scope":"full_dataset", "model":"gpt-6-luna",
            "task_ids":(0..161).map(|n|format!("b{n}")).collect::<Vec<_>>(),
            "task_concurrency":32,"llm_concurrency":32,
            "llm_admission_concurrency":32, "lean_concurrency":16, "wall_seconds":172800,
        }))
        .unwrap()
    }
    #[test]
    fn paper_profile_uses_paper_clever_schedule_and_case_counts() {
        let config = paper_bridge_config_for_scope("gpt-5.4", "full_dataset");
        assert!(config.paper_protocol);
        assert_eq!(config.dataset.as_str(), "clever");
        assert_eq!(config.shuffle_seed, 0);
        assert_eq!(config.folds, 5);
        assert_eq!(config.rounds, 5);
        assert_eq!(config.fixed_positive, 10);
        assert_eq!(config.fixed_negative, 10);
        assert!(!config.allow_partial_fixed);
        config.validate(161).unwrap();
    }
    #[test]
    fn full_wall_extension_preserves_small_scope_and_physical_limits() {
        let mut config = scope_fixture();
        config.wall_seconds = 345600;
        assert!(config.validate_scheduling_and_scope().is_ok());
        assert_eq!(config.denominators()["bridge_heldout"], 161);
        assert_eq!(config.llm_admission_concurrency, 32);
        config.wall_seconds += 1;
        assert!(config.validate_scheduling_and_scope().is_err());
        config.scope = "full".into();
        config.task_ids.truncate(20);
        config.wall_seconds = 28800;
        assert!(config.validate_scheduling_and_scope().is_ok());
        config.wall_seconds += 1;
        assert!(config.validate_scheduling_and_scope().is_err());
        config.scope = "smoke".into();
        assert!(config.validate_scheduling_and_scope().is_err());
        config.wall_seconds = 28800;
        config.task_concurrency = 33;
        assert!(config.validate_scheduling_and_scope().is_err());
    }

    #[test]
    fn subset_scope_accepts_explicit_small_cohort_and_keeps_two_fold_protocol() {
        let mut config = scope_fixture();
        config.scope = "subset".into();
        config.task_ids = (0..4).map(|n| format!("clever_{n}")).collect();
        config.wall_seconds = 14_400;
        config.validate_scheduling_and_scope().unwrap();
        assert_eq!(config.denominators(), json!({"bridge_heldout":4}));
        let paper = bridge_config_for_scope(&config.model, &config.scope);
        paper.validate(4).unwrap();
        assert_eq!(paper.folds, 2);
        assert_eq!(paper.rounds, 1);
        assert!(paper.only_folds.is_none());

        config.task_ids.truncate(1);
        assert!(config.validate_scheduling_and_scope().is_err());
        config.task_ids = (0..21).map(|n| format!("clever_{n}")).collect();
        assert!(config.validate_scheduling_and_scope().is_err());
    }
    #[test]
    fn full_dataset_scope_has_161_denominator_five_folds_and_original_rounds() {
        let mut c = scope_fixture();
        c.validate_scheduling_and_scope().unwrap();
        assert_eq!(c.denominators(), json!({"bridge_heldout":161}));
        let paper = bridge_config_for_scope(&c.model, &c.scope);
        paper.validate(161).unwrap();
        assert_eq!(paper.folds, 5);
        assert_eq!(paper.rounds, 5);
        assert!(paper.only_folds.is_none());
        assert!(
            !paper.paper_protocol,
            "Improved/Luna is not certified original-paper reproduction"
        );
        c.task_ids.truncate(20);
        assert!(c.validate_scheduling_and_scope().is_err());
        c.scope = "full".into();
        assert!(
            c.validate_scheduling_and_scope().is_err(),
            "20-task scope retains8h bound"
        );
        c.wall_seconds = 28800;
        c.validate_scheduling_and_scope().unwrap();
        c.task_concurrency = 0;
        assert!(c.validate_scheduling_and_scope().is_err());
        c.task_concurrency = 33;
        assert!(c.validate_scheduling_and_scope().is_err());
        c.task_concurrency = 8;
        c.scope = "unknown".into();
        assert!(c.validate_scheduling_and_scope().is_err());
    }
    #[test]
    #[ignore = "explicit repository161-task config preflight; zero API/Lean/processes/output"]
    fn full_dataset_repository_preflight_no_model_calls() -> Result<()> {
        let path = PathBuf::from(
            std::env::var_os("NLSPEC_FULL_DATASET_CONFIG")
                .ok_or_else(|| anyhow::anyhow!("set explicit full dataset config"))?,
        );
        let c = Config::load(&path)?;
        ensure!(
            c.scope == "full_dataset" && true,
            "expected standalone full dataset Bridge config"
        );
        ensure!(
            !c.output.exists(),
            "preflight must not create/overwrite run output"
        );
        let roots = repository_roots(&c.repository);
        let manifest = load_repository_manifest(&roots, Dataset::CleverImproved, &c.task_ids)?;
        let tasks = manifest
            .tasks
            .iter()
            .map(|task| {
                let reference = load_improved_private_reference(&roots, &task.id)?;
                Ok(workflow::Task {
                    public: bridge_task(task)?,
                    reference: workflow::Reference::new(
                        bridge::n(sha256_bytes(reference.as_bytes())),
                        bridge::n(reference),
                        None,
                    ),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let parent_path = std::env::var_os("NLSPEC_FULL_DATASET_PARENT_IDENTITY");
        let parent = parent_path
            .map(|path| -> Result<serde_json::Value> {
                Ok(serde_json::from_slice(&std::fs::read(path)?)?)
            })
            .transpose()?;
        if let Some(parent) = &parent {
            let entries: Vec<_> = tasks
                .iter()
                .map(|task| json!({"public": task.public, "reference_revision": task.reference.revision()}))
                .collect();
            ensure!(
                parent["payload"]["tasks"] == json!(entries),
                "ordered public tasks or private reference hashes differ from parent identity"
            );
        }
        let controller = workflow::Controller::new(
            bridge_config_for_scope(&c.model, &c.scope),
            tasks,
            workflow::Prompts {
                encoder: bridge::n("offline"),
                generator: bridge::n("offline"),
                decoder: bridge::n("offline"),
            },
        )?
        .with_task_concurrency(c.task_concurrency)?;
        let partitions = controller.partitions();
        if let Some(parent) = &parent {
            ensure!(
                parent["payload"]["partitions"] == json!(partitions),
                "fold membership or ordering differs from parent identity"
            );
            println!(
                "parent identity matched ordered public tasks, private reference hashes and folds"
            );
        }
        let unique: std::collections::BTreeSet<_> = partitions.iter().flatten().cloned().collect();
        ensure!(
            partitions.len() == 5
                && unique.len() == 161
                && partitions.iter().map(Vec::len).sum::<usize>() == 161,
            "bad full partition coverage"
        );
        ensure!(
            partitions.iter().all(|fold| matches!(fold.len(), 32 | 33)),
            "bad uneven fold sizes"
        );
        let training_records: usize = partitions
            .iter()
            .map(|fold| (161 - fold.len()) * 5 * 2)
            .sum();
        ensure!(
            training_records == 6440,
            "unexpected full training denominator"
        );
        ensure!(
            !c.output.exists(),
            "offline preflight unexpectedly wrote run output"
        );
        println!(
            "full161 preflight: public tasks161, folds {:?}, training records{}, task slots{}, physical admission{}, zero API and no output",
            partitions.iter().map(Vec::len).collect::<Vec<_>>(),
            training_records,
            c.task_concurrency,
            c.llm_admission_concurrency
        );
        Ok(())
    }
    #[test]
    fn partial_fixed_requires_explicit_exploratory_predefined_config() {
        let mut config = scope_fixture();
        config.scope = "one_round".into();
        config.task_ids.truncate(20);
        config.wall_seconds = 28_800;
        config.profile = BridgeProfile::Paper;
        config.predefined = true;
        assert!(config.validate_scheduling_and_scope().is_ok());
        assert!(!method_config(&config).allow_partial_fixed);

        config.allow_partial_fixed = true;
        assert!(config.validate_scheduling_and_scope().is_err());
        config.exploratory = true;
        assert!(config.validate_scheduling_and_scope().is_ok());
        assert!(method_config(&config).allow_partial_fixed);
        assert_eq!(config.denominators()["bridge_heldout"], 20);

        config.scope = "full".into();
        assert!(config.validate_scheduling_and_scope().is_err());
    }

    #[test]
    fn predefined_fixed_proof_counts_require_both_polarities_and_strict_admission() {
        let mut config = scope_fixture();
        config.scope = "subset".into();
        config.task_ids.truncate(20);
        config.wall_seconds = 28_800;
        config.profile = BridgeProfile::Paper;
        config.predefined = true;
        config.fixed_positive = Some(20);
        config.fixed_negative = Some(20);
        assert!(config.validate_scheduling_and_scope().is_ok());
        let paper = method_config(&config);
        assert_eq!((paper.fixed_positive, paper.fixed_negative), (20, 20));
        assert!(!paper.allow_partial_fixed);
        config.fixed_negative = None;
        assert!(config.validate_scheduling_and_scope().is_err());
        config.fixed_negative = Some(0);
        assert!(config.validate_scheduling_and_scope().is_err());
        config.fixed_negative = Some(20);
        config.predefined = false;
        assert!(config.validate_scheduling_and_scope().is_err());
    }
    #[test]
    fn forward_only_rejects_fixed_suite_and_keeps_twenty_task_scope() {
        let mut config = scope_fixture();
        config.scope = "subset".into();
        config.task_ids.truncate(20);
        config.wall_seconds = 28_800;
        config.profile = BridgeProfile::Paper;
        config.predefined = true;
        config.forward_only = true;
        assert!(config.validate_scheduling_and_scope().is_ok());
        config.standard_evaluation = Some("unused".into());
        assert!(config.validate_scheduling_and_scope().is_err());
        config.standard_evaluation = None;
        config.predefined = false;
        assert!(config.validate_scheduling_and_scope().is_err());
    }

    #[test]
    fn predefined_seed_prompt_is_packaged() {
        let library = common::PromptLibrary::new(Path::new("."));
        assert!(
            !library
                .load("rust_bridge_experiment_manual")
                .unwrap()
                .trim()
                .is_empty()
        );
    }

    #[test]
    fn one_round_scope_runs_both_folds_with_twenty_heldout_tasks() {
        let mut config = scope_fixture();
        config.scope = "one_round".into();
        config.task_ids.truncate(20);
        config.wall_seconds = 28800;
        assert!(config.validate_scheduling_and_scope().is_ok());
        assert_eq!(config.denominators()["bridge_heldout"], 20);
        let paper = method_config(&config);
        assert_eq!(paper.folds, 2);
        assert_eq!(paper.rounds, 1);
        assert_eq!(paper.only_folds, None);
    }

    #[test]
    fn status_denominators_follow_full_smoke_and_selected_mode() {
        let mut config: Config = serde_json::from_value(json!({
            "schema":"specbridge-rs/v1", "repository":".", "output":"unused",
            "scope":"full", "model":"gpt-6-luna",
            "task_ids":vec!["b";20],
            "llm_concurrency":32,
            "llm_admission_concurrency":8, "lean_concurrency":16, "wall_seconds":28800,
        }))
        .unwrap();
        assert_eq!(config.denominators(), json!({"bridge_heldout":20}));
        config.scope = "smoke".into();
        assert_eq!(config.denominators(), json!({"bridge_heldout":10}));
    }
    #[test]
    fn bridge_config_rejects_removed_matrix_and_old_schema() {
        let source = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/configs/forward20.json"
        ))
        .unwrap();
        let mut value: serde_json::Value = serde_json::from_slice(&source).unwrap();
        value["matrix_ids"] = json!(["clever_0"]);
        assert!(serde_json::from_value::<Config>(value.clone()).is_err());
        value.as_object_mut().unwrap().remove("matrix_ids");
        value["schema"] = json!("rust-native-live/v1");
        let config: Config = serde_json::from_value(value).unwrap();
        assert!(Config::from_typed(config).is_err());
    }
}
