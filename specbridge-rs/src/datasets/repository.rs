//! Native, offline adapters for the repository layouts documented in DATASETS.md.
//! No subprocesses, directory crawling, reference Python, tests or environment files.
use crate::types::{Dataset, PublicTask};
use anyhow::{Context, Result, ensure};
use std::collections::HashSet;
use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use sha2::{Digest, Sha256};

#[cfg(test)]
#[path = "repository_tests.rs"]
mod tests;

use crate::datasets::lean::{self, Lexed};
use crate::datasets::{
    MAX_MANIFEST_BYTES, PUBLIC_MANIFEST_SCHEMA, PublicManifest, PublicTaskLoader,
};

/// Exact dataset directories, not the enclosing checkout. Paths need not be UTF-8.
#[derive(Debug, Clone)]
pub struct RepositoryRoots {
    pub clever_original: PathBuf,
    pub clever_improved: PathBuf,
    pub verina_original: PathBuf,
}

impl RepositoryRoots {
    pub fn new(
        clever_original: impl Into<PathBuf>,
        clever_improved: impl Into<PathBuf>,
        verina_original: impl Into<PathBuf>,
    ) -> Self {
        Self {
            clever_original: clever_original.into(),
            clever_improved: clever_improved.into(),
            verina_original: verina_original.into(),
        }
    }
}

/// Typed fail-closed result for an unreviewed dataset or unsupported source form.
#[derive(Debug)]
pub struct Unsupported {
    pub dataset: Dataset,
    pub reason: String,
}
impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "unsupported public projection for {:?}: {}",
            self.dataset, self.reason
        )
    }
}
impl std::error::Error for Unsupported {}

#[derive(Debug, Clone)]
pub struct RepositoryTaskLoader {
    roots: RepositoryRoots,
}
impl RepositoryTaskLoader {
    pub fn new(roots: RepositoryRoots) -> Self {
        Self { roots }
    }

    pub fn load_manifest(&self, dataset: Dataset, task_ids: &[String]) -> Result<PublicManifest> {
        load_repository_manifest(&self.roots, dataset, task_ids)
    }
}
impl PublicTaskLoader for RepositoryTaskLoader {
    async fn load_public_tasks(
        &self,
        dataset: Dataset,
        task_ids: Vec<String>,
    ) -> Result<Vec<PublicTask>> {
        // File reads are bounded but synchronous; keep them off the async executor.
        let roots = self.roots.clone();
        tokio::task::spawn_blocking(move || {
            load_repository_manifest(&roots, dataset, &task_ids).map(|manifest| manifest.tasks)
        })
        .await
        .context("repository adapter worker failed")?
    }
}

/// Load exactly a caller-frozen cohort, in order; never sample, substitute or skip.
/// CLEVER IDs follow official family numbering (125/129 map to source 129/125).
/// Revision denotes only unverified local files, NOT a checked Git revision/hash.
/// This adapter checks declaration agreement, not Lean typing or semantic validity.
///
/// VerinaOriginal is explicitly unsupported: actual task.json + task.lean contracts
/// include a hidden `<name>_precond` proof argument, and solution/pre/post auxiliary
/// definitions are not classified as public. Dropping that argument or publishing
/// those definitions would change the contract or expose reference material.
pub fn load_repository_manifest(
    roots: &RepositoryRoots,
    dataset: Dataset,
    task_ids: &[String],
) -> Result<PublicManifest> {
    ensure!(!task_ids.is_empty(), "requested cohort must not be empty");
    let mut seen = HashSet::new();
    for id in task_ids {
        ensure!(
            !id.trim().is_empty() && id == id.trim(),
            "invalid requested task ID"
        );
        ensure!(seen.insert(id), "duplicate requested task ID: {id}");
    }
    if dataset == Dataset::VerinaOriginal {
        return Err(Unsupported { dataset, reason: "original task.json/task.lean signature depends on hidden preconditions and unclassified auxiliaries; no safe unchanged public projection".into() }.into());
    }
    let mut tasks = Vec::with_capacity(task_ids.len());
    for id in task_ids {
        let number_text = id
            .strip_prefix("clever_")
            .context("expected canonical clever_NUMBER task ID")?;
        let number: u16 = number_text.parse().context("invalid CLEVER task number")?;
        ensure!(
            number_text == number.to_string(),
            "noncanonical CLEVER task ID: {id}"
        );
        let source_number = if dataset == Dataset::Clever || !roots.clever_improved.join("clever_0.json").is_file() {
            match number {
                125 => 129,
                129 => 125,
                other => other,
            }
        } else {
            number
        };
        let task = match dataset {
            Dataset::Clever => original(
                &roots
                    .clever_original
                    .join(format!("problem_{source_number}.lean")),
                id,
            ),
            Dataset::CleverImproved => improved(roots, source_number, id),
            Dataset::VerinaOriginal => unreachable!(),
        }
        .with_context(|| format!("{dataset:?} task {id} (source {source_number})"))?;
        tasks.push(task);
    }
    let manifest = PublicManifest {
        schema: PUBLIC_MANIFEST_SCHEMA.into(),
        dataset,
        source_revision: "unverified-local-files".into(),
        tasks,
    };
    manifest.validate()?;
    Ok(manifest)
}

fn read(path: &Path) -> Result<String> {
    let file = std::fs::File::open(path)
        .with_context(|| format!("cannot open dataset source {}", path.display()))?;
    let mut bytes = Vec::new();
    file.take(MAX_MANIFEST_BYTES + 1).read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() as u64 <= MAX_MANIFEST_BYTES,
        "dataset source exceeds size limit"
    );
    String::from_utf8(bytes)
        .with_context(|| format!("dataset source is not UTF-8: {}", path.display()))
}

fn original(path: &Path, id: &str) -> Result<PublicTask> {
    let source = read(path)?;
    let lexed = lean::lex(&source)?;
    ensure!(
        lean::namespaces(&lexed.code)?.is_empty(),
        "unsupported Original namespace environment"
    );
    lean::audit_environment(&lexed.code, &[""])?;
    let sections = lean::sections(&source, &lexed)?;
    let natural_language = original_nl(lean::required(&sections, "problem_details")?)?;
    let signature_section = lean::required(&sections, "implementation_signature")?;
    let declaration_source = lean::direct_namespace(signature_section)?;
    let declaration = lean::declaration(&declaration_source, "implementation")?;
    ensure!(
        lean::lex(&declaration_source)?.code[..declaration.separator].trim() == declaration.header,
        "unreviewed code before implementation_signature"
    );
    // Signature sections must end at :=, not contain the canonical body.
    ensure!(
        signature_section[declaration.separator..].trim() == ":=",
        "implementation_signature contains a body or unsupported separator"
    );
    let spec_source = lean::direct_namespace(lean::required(&sections, "problem_spec")?)?;
    let mut spec = lean::declaration(&spec_source, "problem_spec")?;
    // Legacy originals infer Prop from an outer quantifier after local lets.
    // Keep that reviewed form without treating an arbitrary inferred result as Prop.
    if spec.output.is_none() {
        lean::legacy_proposition(&spec_source, &spec)?;
        spec.output = Some("Prop".into());
    }
    lean::check_contract(&declaration, &spec)?;
    let support = public_imports(&lexed, Dataset::Clever)?;
    public_task(id, natural_language, declaration.header, support)
}

fn improved_source(roots: &RepositoryRoots, number: u16) -> Result<String> {
    let bundle = roots.clever_improved.join(format!("clever_{number}.json"));
    if bundle.is_file() {
        let value: serde_json::Value = serde_json::from_str(&read(&bundle)?)?;
        ensure!(
            value["schema"] == "clever-dataset-review/v1"
                && value["task_id"] == format!("clever_{number}")
                && value["problem_id"] == number,
            "CLEVER dataset instance identity mismatch: {}", bundle.display()
        );
        let source = value["source"]["lean_source"].as_str()
            .context("CLEVER dataset instance has no Lean source")?;
        let expected_file = format!("clever-improving/CleverDataset/ImprovedMickey/Problem{number}.lean");
        ensure!(value["source"]["file"] == expected_file, "CLEVER dataset source path mismatch");
        let digest = Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        ensure!(value["source"]["sha256"] == digest, "CLEVER dataset source hash mismatch");
        return Ok(source.to_owned());
    }
    read(&roots.clever_improved.join(format!("Problem{number}.lean")))
}

fn improved(roots: &RepositoryRoots, number: u16, id: &str) -> Result<PublicTask> {
    let source = improved_source(roots, number)?;
    let lexed = lean::lex(&source)?;
    let namespaces = lean::namespaces(&lexed.code)?;
    let family = format!("P{number:03}");
    lean::audit_environment(
        &lexed.code,
        &[&format!("{family}.Spec"), &format!("{family}.Impl")],
    )?;
    let family_ranges = namespaces
        .get(&family)
        .context("missing Improved family namespace")?;
    ensure!(
        family_ranges.len() == 1,
        "ambiguous Improved family namespace"
    );
    let spec_ranges = namespaces
        .get(&format!("{family}.Spec"))
        .context("missing Improved Spec namespace")?;
    ensure!(spec_ranges.len() == 1, "ambiguous Improved Spec namespace");
    let impl_ranges = namespaces
        .get(&format!("{family}.Impl"))
        .context("missing Improved Impl namespace")?;
    let impl_code = impl_ranges
        .iter()
        .map(|range| lean::direct_namespace(&source[range.clone()]))
        .collect::<Result<Vec<_>>>()?
        .join("\n");
    let implementation = lean::declaration(&impl_code, "implementation")?;
    let spec_code = lean::direct_namespace(&source[spec_ranges[0].clone()])?;
    let spec = lean::declaration(&spec_code, "problem_spec")?;
    lean::check_contract(&implementation, &spec)?;
    let mut public_comments = Vec::new();
    for range in &lexed.block_comments {
        if range.end > family_ranges[0].start {
            continue;
        }
        let comment = source[range.start + 2..range.end - 2]
            .trim_start_matches('!')
            .trim();
        if let Some(prose) = comment.strip_prefix("Function:") {
            ensure!(
                prose
                    .trim()
                    .lines()
                    .skip(1)
                    .any(|line| !line.trim().is_empty()),
                "missing Improved Function prose"
            );
            public_comments.push(prose.trim().to_owned());
        }
    }
    ensure!(
        public_comments.len() <= 1,
        "ambiguous Improved Function comment"
    );
    let natural_language = if let Some(prose) = public_comments.pop() {
        prose
    } else {
        // Explicit Python-loader fallback: only the public original metadata,
        // never original spec/body or a revised hidden comment. No IO failure fallback.
        let original_source = read(&roots.clever_original.join(format!("problem_{number}.lean")))?;
        let original_lexed = lean::lex(&original_source)?;
        let sections = lean::sections(&original_source, &original_lexed)?;
        original_nl(lean::required(&sections, "problem_details")?)?
    };
    let support = public_imports(&lexed, Dataset::CleverImproved)?;
    public_task(id, natural_language, implementation.header, support)
}

fn public_task(
    id: &str,
    natural_language: String,
    signature: String,
    support_definitions: Vec<String>,
) -> Result<PublicTask> {
    for value in std::iter::once(&natural_language)
        .chain(std::iter::once(&signature))
        .chain(support_definitions.iter())
    {
        for marker in [
            "problem_spec",
            "canonical_python",
            "reference_python",
            "correctness_proof",
            "gold_labels",
        ] {
            ensure!(
                !value.contains(marker),
                "private marker in public projection: {marker}"
            );
        }
    }
    Ok(PublicTask {
        id: id.into(),
        natural_language,
        signature,
        support_definitions,
    })
}

// Preserve reviewed public library support as imports, not copied helper bodies.
// Local aliases/dependent helpers are rejected by the type grammar, never omitted.
fn public_imports(lexed: &Lexed, dataset: Dataset) -> Result<Vec<String>> {
    let mut result = Vec::new();
    for line in lexed.code.split_inclusive('\n') {
        if let Some(module) = line.trim().strip_prefix("import ") {
            let module = module.trim();
            // Revised files also import proved originals. Never expose those.
            if dataset == Dataset::CleverImproved
                && module.starts_with("CleverDataset.proved.problem_")
            {
                continue;
            }
            let allowed = match dataset {
                Dataset::Clever => matches!(module, "Imports.AllImports" | "Std"),
                // Reviewed pinned Mathlib module defines only the generic
                // List.Palindrome relation/theorems; no task/private oracle.
                Dataset::CleverImproved => {
                    matches!(module, "CleverImports" | "Mathlib.Data.List.Palindrome")
                }
                Dataset::VerinaOriginal => false,
            };
            ensure!(allowed, "unreviewed support import: {module}");
            let import = format!("import {module}");
            if !result.contains(&import) {
                result.push(import);
            }
        }
    }
    ensure!(!result.is_empty(), "missing reviewed public support import");
    Ok(result)
}

/// The original files use a small YAML-like metadata block, not JSON/YAML input.
/// Parse only the observed scalar/| forms. Never fall back to raw metadata, since
/// it also contains evaluator test cases. Preserve multiline NL indentation.
fn original_nl(details: &str) -> Result<String> {
    let details = details.trim();
    let body = details
        .strip_prefix("/--")
        .and_then(|text| text.strip_suffix("-/"))
        .context("expected original metadata doc comment")?
        .trim();
    let lines: Vec<_> = body.lines().collect();
    let mut values = std::collections::HashMap::new();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.trim().is_empty() {
            i += 1;
            continue;
        }
        let (key, value) = line.split_once(':').context("malformed metadata key")?;
        ensure!(key == key.trim(), "unexpected metadata indentation");
        ensure!(
            matches!(
                key,
                "function_signature"
                    | "docstring"
                    | "test_cases"
                    | "Note"
                    | "note"
                    | "Note(Meghana)"
            ),
            "unknown original metadata field: {key}"
        );
        ensure!(!values.contains_key(key), "duplicate metadata field: {key}");
        i += 1;
        let start = i;
        while i < lines.len()
            && (lines[i].trim().is_empty() || lines[i].starts_with(char::is_whitespace))
        {
            i += 1;
        }
        let text = if matches!(key, "test_cases" | "Note" | "note" | "Note(Meghana)") {
            String::new()
        } else if value.trim() == "|" {
            let indent = lines[start..i]
                .iter()
                .filter(|line| !line.trim().is_empty())
                .map(|line| line.len() - line.trim_start().len())
                .min()
                .unwrap_or(0);
            lines[start..i]
                .iter()
                .map(|line| {
                    if line.len() >= indent {
                        &line[indent..]
                    } else {
                        ""
                    }
                })
                .collect::<Vec<_>>()
                .join("\n")
                .trim()
                .to_owned()
        } else {
            ensure!(
                lines[start..i].iter().all(|line| line.trim().is_empty()),
                "unsupported metadata scalar continuation"
            );
            unquote(value.trim())?
        };
        values.insert(key, text);
    }
    let signature = values
        .get("function_signature")
        .context("missing metadata function_signature")?;
    let description = values
        .get("docstring")
        .context("missing metadata docstring")?;
    ensure!(
        !signature.trim().is_empty() && !description.trim().is_empty(),
        "empty public metadata"
    );
    Ok(format!("{signature}\n\"\"\"{description}\"\"\""))
}

fn unquote(value: &str) -> Result<String> {
    if value.starts_with('"') || value.starts_with('\'') {
        let quote = value.as_bytes()[0] as char;
        ensure!(
            value.len() >= 2 && value.ends_with(quote),
            "unterminated metadata scalar quote"
        );
        // Match the existing loader: literal unquoting, no YAML escape evaluation.
        Ok(value[1..value.len() - 1].into())
    } else {
        ensure!(
            !matches!(value, "null" | "~" | "[]" | "{}" | ">"),
            "unsupported metadata scalar"
        );
        Ok(value.into())
    }
}

pub fn load_original_private_reference(roots: &RepositoryRoots, id: &str) -> Result<String> {
    let number: u16 = id
        .strip_prefix("clever_")
        .context("invalid task id")?
        .parse()?;
    let source_number = match number {
        125 => 129,
        129 => 125,
        other => other,
    };
    let source = read(
        &roots
            .clever_original
            .join(format!("problem_{source_number}.lean")),
    )?;
    let lexed = lean::lex(&source)?;
    let sections = lean::sections(&source, &lexed)?;
    let spec = lean::direct_namespace(lean::required(&sections, "problem_spec")?)?;
    Ok(spec)
}

/// passed to the explicit Python proxy at evaluation time and is never exposed
/// through the public task projection.
pub fn load_clever_canonical_python(roots: &RepositoryRoots, id: &str) -> Result<Option<String>> {
    let number: u16 = id
        .strip_prefix("clever_")
        .context("invalid task id")?
        .parse()?;
    let path = roots
        .clever_original
        .parent()
        .and_then(Path::parent)
        .context("CLEVER source root has no src parent")?
        .join("reference_human_eval_python_rust/human_eval_python")
        .join(format!("{number}.py"));
    if !path.is_file() {
        return Ok(None);
    }
    Ok(Some(std::fs::read_to_string(path)?))
}

pub fn load_improved_private_reference(roots: &RepositoryRoots, id: &str) -> Result<String> {
    let number: u16 = id
        .strip_prefix("clever_")
        .context("invalid task id")?
        .parse()?;
    let number = if roots.clever_improved.join("clever_0.json").is_file() {
        number
    } else {
        match number {
            125 => 129,
            129 => 125,
            other => other,
        }
    };
    let source = improved_source(roots, number)?;
    let lexed = lean::lex(&source)?;
    let namespaces = lean::namespaces(&lexed.code)?;
    let name = format!("P{number:03}.Spec");
    let ranges = namespaces
        .get(&name)
        .context("private Spec namespace missing")?;
    ensure!(ranges.len() == 1, "ambiguous private Spec namespace");
    let spec = &ranges[0];
    let body = lean::direct_namespace(&source[spec.clone()])?;

    // Only these reviewed references depend on declarations in the family
    // namespace. Preserve the existing bytes for all other task references.
    let helpers: &[&str] = match number {
        119 => &["match_parens_balanced_aux", "match_parens_balanced"],
        156 => &["miniRomanDigit", "intToMiniRomanSpec"],
        _ => return Ok(body),
    };
    let family = format!("P{number:03}");
    let parents = namespaces
        .get(&family)
        .context("private family namespace missing")?;
    ensure!(parents.len() == 1, "ambiguous private family namespace");
    // `spec.start` is immediately after the namespace command. Cut before
    // that line so the helpers and the spec elaborate in the same scope.
    let spec_open = lexed.code[..spec.start]
        .strip_suffix('\n')
        .context("missing private Spec opening line")?;
    let spec_open = spec_open.rfind('\n').map_or(0, |index| index + 1);
    let parent = &parents[0];
    ensure!(
        parent.start <= spec_open
            && spec.end <= parent.end
            && lexed.code[spec_open..spec.start]
                .split_whitespace()
                .eq(["namespace", "Spec"]),
        "private Spec must be nested in its family namespace"
    );
    let prefix = &source[parent.start..spec_open];
    let prefix_code = &lexed.code[parent.start..spec_open];
    let mut expected = helpers.iter().copied();
    for line in prefix_code.lines().filter(|line| !line.trim().is_empty()) {
        let mut words = line.split_whitespace();
        let first = words.next().expect("nonempty line");
        // The reviewed blocks have flush-left `def`s and indented bodies.
        // Reject extra commands instead of broadening the reference context.
        if !line.starts_with(char::is_whitespace) {
            let name = expected
                .next()
                .context("unexpected private helper declaration")?;
            ensure!(
                first == "def" && words.next().map(|word| word.trim_end_matches(':')) == Some(name),
                "expected private helper def {name}"
            );
        } else {
            // Lean permits indented commands at top level too. The reviewed
            // helper continuations have only equation, let and result lines.
            ensure!(
                matches!(
                    first,
                    "|" | "match" | "let" | "match_parens_balanced_aux" | "thousands"
                ),
                "unexpected private helper continuation"
            );
        }
    }
    ensure!(
        expected.next().is_none(),
        "missing private helper declaration"
    );
    audit_native_lean_fragment(prefix)?;
    Ok(format!("{prefix}\n{body}"))
}

/// Reject generated Lean trust bypasses outside comments/string literals.
pub fn audit_native_lean_fragment(source: &str) -> Result<()> {
    let lexed = lean::lex(source)?;
    let code = lexed.code;
    let words = code.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'));
    let banned = [
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "extern",
        "elab",
        "macro",
        "syntax",
        "run_tac",
        "skipKernelTC",
        "debug.skipKernelTC",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "set_option",
        "import",
    ];
    ensure!(
        !code.contains('#')
            && !code.contains("nlspec_checked_")
            && !code.contains("```")
            && !words.into_iter().any(|w| banned.contains(&w)),
        "untrusted Lean command/axiom/bypass rejected"
    );
    Ok(())
}
