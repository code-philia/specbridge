//! Reusable nested data carried by individual agent requests.
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DependencyContext {
    #[serde(default)]
    pub reference_specification: Option<String>,
    #[serde(default)]
    pub specification_source: Option<String>,
    #[serde(default)]
    pub interpretation: Option<String>,
    pub support_definitions: Vec<String>,
    pub reviewed_module_sources: Vec<ModuleSource>,
    pub standard_library_imports: Vec<String>,
    pub core_dependency_sources: Vec<CoreSource>,
    pub unresolved_imports: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ModuleSource {
    pub module: String,
    pub source: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoreSource {
    pub module: String,
    pub toolchain: String,
    pub source: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ArtifactContract {
    pub expected_declaration: String,
    pub artifact_kind: String,
    pub result_sort: String,
    pub implementation_role: String,
    pub quantification: String,
    pub public_signature: String,
    pub public_signature_role: String,
    pub requires_top_level_implementation: bool,
    pub input_scope: String,
    pub output_obligation_review: Vec<String>,
}
