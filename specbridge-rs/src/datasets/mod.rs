//! Public task loader contract; no legacy dataset is silently reinterpreted.

use crate::types::{Dataset, PublicTask};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::future::Future;
use std::path::{Path, PathBuf};
use tokio::io::AsyncReadExt;

mod lean;
mod repository;
use crate::interop::{TypeDesc, ValueType};
pub use repository::{
    RepositoryRoots, RepositoryTaskLoader, Unsupported, audit_native_lean_fragment,
    load_clever_canonical_python, load_improved_private_reference, load_original_private_reference,
    load_repository_manifest,
};

pub const PUBLIC_MANIFEST_SCHEMA: &str = "rust-public-tasks/v1";
pub const MAX_MANIFEST_BYTES: u64 = 16 * 1024 * 1024;

/// Derive the executable, data-only task DSL from the exact public declaration.
/// Unsupported or dependent parameter types fail closed.
pub fn type_desc_from_signature(signature: &str) -> Result<TypeDesc> {
    let declaration = lean::declaration(&format!("{signature} := ()"), "implementation")?;
    ensure!(
        declaration.header == signature.trim(),
        "signature contains unsupported declarations or trailing source"
    );
    let mut function = lean::function_type(&declaration)?;
    let mut arguments = Vec::new();
    while let crate::interop::LeanType::Arrow { left, right } = function {
        let argument = ValueType::try_from(left.as_ref())?;
        argument.validate_codec()?;
        arguments.push(argument);
        function = *right;
    }
    let result = ValueType::try_from(&function)?;
    result.validate_codec()?;
    TypeDesc::from_value_types(arguments, result)
}

/// Explicit public projection, not an importer for legacy dataset objects.
/// A source revision is caller-declared provenance, not a verified fingerprint.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicManifest {
    pub schema: String,
    pub dataset: Dataset,
    pub source_revision: String,
    pub tasks: Vec<PublicTask>,
}

/// Domain-owned manifest. Construction validates shape, not provenance or Lean semantics.
/// No Deserialize/DerefMut: callers cannot bypass validation or mutate its contents.
#[derive(Debug, Clone)]
pub struct ValidatedPublicManifest(PublicManifest);

impl TryFrom<PublicManifest> for ValidatedPublicManifest {
    type Error = anyhow::Error;

    fn try_from(manifest: PublicManifest) -> Result<Self> {
        manifest.validate()?;
        Ok(Self(manifest))
    }
}

impl ValidatedPublicManifest {
    pub fn as_manifest(&self) -> &PublicManifest {
        &self.0
    }

    pub fn into_manifest(self) -> PublicManifest {
        self.0
    }

    pub fn select(&self, dataset: Dataset, task_ids: &[String]) -> Result<Vec<PublicTask>> {
        self.0.select(dataset, task_ids)
    }
}

impl PublicManifest {
    pub fn validate(&self) -> Result<()> {
        ensure!(
            self.schema == PUBLIC_MANIFEST_SCHEMA,
            "unsupported public manifest schema"
        );
        ensure!(
            !self.source_revision.trim().is_empty(),
            "source_revision must not be empty"
        );
        ensure!(!self.tasks.is_empty(), "public manifest must contain tasks");
        let mut ids = HashSet::new();
        for task in &self.tasks {
            ensure!(
                !task.id.trim().is_empty() && task.id == task.id.trim(),
                "task ID must be nonempty without surrounding whitespace"
            );
            ensure!(
                ids.insert(&task.id),
                "duplicate public task ID: {}",
                task.id
            );
            ensure!(
                !task.natural_language.trim().is_empty(),
                "task {} has empty natural language",
                task.id
            );
            ensure!(
                !task.signature.trim().is_empty(),
                "task {} has empty signature",
                task.id
            );
            ensure!(
                task.support_definitions
                    .iter()
                    .all(|value| !value.trim().is_empty()),
                "task {} has an empty support definition",
                task.id
            );
        }
        Ok(())
    }

    /// Missing IDs are errors, never omitted; selection order is caller-owned.
    pub fn select(&self, dataset: Dataset, task_ids: &[String]) -> Result<Vec<PublicTask>> {
        self.validate()?;
        ensure!(self.dataset == dataset, "dataset identity mismatch");
        ensure!(!task_ids.is_empty(), "requested cohort must not be empty");
        let tasks: HashMap<_, _> = self.tasks.iter().map(|task| (&task.id, task)).collect();
        let mut seen = HashSet::new();
        task_ids
            .iter()
            .map(|id| {
                ensure!(seen.insert(id), "duplicate requested task ID: {id}");
                tasks
                    .get(id)
                    .map(|task| (*task).clone())
                    .with_context(|| format!("public task not found: {id}"))
            })
            .collect()
    }
}

/// Reads a caller-selected public projection only; does not load .env or discover
/// private sources. Field validation cannot establish semantic absence of gold
/// embedded inside caller-provided strings; producing a safe projection is still
/// the adapter owner's responsibility.
pub async fn read_public_manifest(path: &Path) -> Result<PublicManifest> {
    let file = tokio::fs::File::open(path)
        .await
        .with_context(|| format!("cannot open public manifest {}", path.display()))?;
    let mut bytes = Vec::new();
    file.take(MAX_MANIFEST_BYTES + 1)
        .read_to_end(&mut bytes)
        .await?;
    ensure!(
        bytes.len() as u64 <= MAX_MANIFEST_BYTES,
        "public manifest exceeds {MAX_MANIFEST_BYTES} bytes"
    );
    let manifest: PublicManifest =
        serde_json::from_slice(&bytes).context("invalid public manifest JSON")?;
    manifest.validate()?;
    Ok(manifest)
}

pub struct JsonManifestLoader {
    path: PathBuf,
}

impl JsonManifestLoader {
    pub fn new(path: impl Into<PathBuf>) -> Self {
        Self { path: path.into() }
    }
}

impl PublicTaskLoader for JsonManifestLoader {
    async fn load_public_tasks(
        &self,
        dataset: Dataset,
        task_ids: Vec<String>,
    ) -> Result<Vec<PublicTask>> {
        read_public_manifest(&self.path)
            .await?
            .select(dataset, &task_ids)
    }
}

/// Implementations must return the exact requested order, including explicit
/// failures for unsupported types. References belong to separate oracle inputs.
pub trait PublicTaskLoader: Send + Sync {
    fn load_public_tasks(
        &self,
        dataset: Dataset,
        task_ids: Vec<String>,
    ) -> impl Future<Output = Result<Vec<PublicTask>>> + Send;
}

pub fn input_boundary(dataset: Dataset) -> &'static str {
    match dataset {
        Dataset::Clever => "Original CLEVER; do not alias Improved or Enhanced",
        Dataset::CleverImproved => "CLEVER Improved; preserve its own source and IO contract",
        Dataset::VerinaOriginal => "VERINA original; no canonical Python implementation is assumed",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn manifest() -> PublicManifest {
        PublicManifest {
            schema: PUBLIC_MANIFEST_SCHEMA.into(),
            dataset: Dataset::CleverImproved,
            source_revision: "offline-fixture-not-benchmark".into(),
            tasks: ["a", "b"]
                .into_iter()
                .map(|id| PublicTask {
                    id: id.into(),
                    natural_language: "fixture NL".into(),
                    signature: "fixture signature".into(),
                    support_definitions: vec![],
                })
                .collect(),
        }
    }

    #[test]
    fn selection_preserves_exact_requested_order() {
        let tasks = manifest()
            .select(Dataset::CleverImproved, &["b".into(), "a".into()])
            .unwrap();
        assert_eq!(
            tasks
                .iter()
                .map(|task| task.id.as_str())
                .collect::<Vec<_>>(),
            ["b", "a"]
        );
    }

    #[test]
    fn missing_duplicate_empty_and_wrong_dataset_are_errors() {
        let source = manifest();
        for ids in [vec![], vec!["missing".into()], vec!["a".into(), "a".into()]] {
            assert!(source.select(Dataset::CleverImproved, &ids).is_err());
        }
        assert!(source.select(Dataset::Clever, &["a".into()]).is_err());
    }

    #[test]
    fn empty_required_fields_and_duplicate_source_ids_are_errors() {
        let mut value = manifest();
        value.tasks[0].natural_language.clear();
        assert!(value.validate().is_err());
        value = manifest();
        value.tasks[0].signature.clear();
        assert!(value.validate().is_err());
        value = manifest();
        value.tasks[1].id = "a".into();
        assert!(value.validate().is_err());
        value = manifest();
        value.source_revision.clear();
        assert!(value.validate().is_err());
        value = manifest();
        value.schema = "legacy".into();
        assert!(value.validate().is_err());
    }

    #[test]
    fn rejects_private_fields_at_manifest_and_task_boundaries() {
        for field in [
            "reference",
            "problem_spec",
            "canonical_python",
            "canonical_implementation",
            "gold_labels",
        ] {
            let mut value = serde_json::to_value(manifest()).unwrap();
            value[field] = "private".into();
            assert!(serde_json::from_value::<PublicManifest>(value).is_err());
            let mut value = serde_json::to_value(manifest()).unwrap();
            value["tasks"][0][field] = "private".into();
            assert!(serde_json::from_value::<PublicManifest>(value).is_err());
        }
    }
}
