//! Read the pinned StandardProgramTests Python-reference labels as fixed inputs.
//! Their labels are Python equality evidence, not Lean reference proofs.
use super::bridge::n;
use crate::interop::TypeDesc;
use crate::interop::ValueType;
use crate::method::workflow::{Evidence, FixedInputs, TestCase, ValidatedCase};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path, process::Command};

fn string<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value[key]
        .as_str()
        .with_context(|| format!("missing {key}"))
}

/// The upstream reader verifies every file hash, reference migration, and
/// Python equality label. It runs locally without a model or Lean request.
fn verify_upstream(directory: &Path) -> Result<()> {
    let python = std::env::var_os("NLSPEC_CANONICAL_PYTHON").unwrap_or_else(|| "python3".into());
    let code = "import sys; from pathlib import Path; root=Path(sys.argv[1]); sys.path.insert(0,str(root.parent)); from export_evaluation import load_evaluation; load_evaluation(root,require_complete=False)";
    let output = Command::new(python)
        .args(["-c", code])
        .arg(directory)
        .output()
        .context("verify StandardProgramTests export")?;
    ensure!(
        output.status.success(),
        "StandardProgramTests export validation failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(())
}

pub fn load(
    directory: &Path,
    tasks: &[(String, TypeDesc)],
) -> Result<BTreeMap<usize, FixedInputs>> {
    let manifest: Value = serde_json::from_slice(&fs::read(directory.join("manifest.json"))?)?;
    if manifest["schema"] == "clever-dataset-review-manifest/v1" {
        return load_review_bundle(directory, tasks);
    }
    verify_upstream(directory)?;
    ensure!(
        manifest["schema"] == "python-reference-evaluation-v1"
            && manifest["target_per_polarity"] == 20,
        "unexpected StandardProgramTests schema or denominator"
    );
    let entries = manifest["problems"]
        .as_array()
        .context("missing problem manifest")?;
    let mut suites = BTreeMap::new();
    for (index, (id, task_type)) in tasks.iter().enumerate() {
        let number: usize = id
            .strip_prefix("clever_")
            .context("invalid CLEVER ID")?
            .parse()?;
        let entry = entries
            .iter()
            .find(|entry| entry["problem_id"] == number)
            .with_context(|| format!("missing StandardProgramTests entry for {id}"))?;
        let filename = string(entry, "file")?;
        ensure!(
            filename == format!("Problem{number}.json"),
            "unexpected case path for {id}"
        );
        let data: Value = serde_json::from_slice(&fs::read(directory.join(filename))?)?;
        ensure!(
            data["schema"] == "python-reference-evaluation-v1"
                && data["problem_id"] == number
                && data["complete"] == true
                && data["target_per_polarity"] == 20,
            "incomplete or mismatched StandardProgramTests data for {id}"
        );
        let declared_result = task_type.result_value_type()?;
        let hint = ValueType::parse(string(&data, "lean_output_type_hint")?)?;
        ensure!(
            hint == declared_result,
            "StandardProgramTests result type hint disagrees with public signature for {id}"
        );
        let mut cases = Vec::with_capacity(40);
        for (positive, key) in [(true, "positive"), (false, "negative")] {
            let rows = data[key]
                .as_array()
                .with_context(|| format!("missing {key} for {id}"))?;
            ensure!(rows.len() == 20, "{id} has fewer than 20 {key} cases");
            for row in rows {
                ensure!(
                    row["expected_label"] == positive,
                    "invalid {key} label for {id}"
                );
                let arguments = row["inputs"]["items"]
                    .as_array()
                    .context("StandardProgramTests inputs must be a tagged list")?;
                ensure!(
                    row["inputs"]["type"] == "list",
                    "unexpected input tag for {id}"
                );
                let case_id = string(row, "case_id")?;
                let point = json!({"arguments":arguments,"output":row["candidate_output"]});
                let validation = match task_type.decode_point(arguments, &row["candidate_output"]) {
                    Ok(_) => Evidence::Pass {
                        receipt: n(format!("{}#{case_id}", directory.join(filename).display())),
                        evidence: n(
                            "Python reference equality label; task values type-checked; Lean reference proof not asserted",
                        ),
                    },
                    Err(error) => Evidence::Unknown {
                        reason: n(format!(
                            "task value type mismatch for {id} {case_id}: {error:#}"
                        )),
                    },
                };
                cases.push(ValidatedCase {
                    case: TestCase {
                        id: n(format!("standard-{case_id}")),
                        positive,
                        input_output: n(serde_json::to_string(&point)?),
                    },
                    validation,
                });
            }
        }
        suites.insert(index, FixedInputs { cases });
    }
    Ok(suites)
}

fn load_review_bundle(
    directory: &Path,
    tasks: &[(String, TypeDesc)],
) -> Result<BTreeMap<usize, FixedInputs>> {
    let mut suites = BTreeMap::new();
    for (index, (id, task_type)) in tasks.iter().enumerate() {
        let number: usize = id
            .strip_prefix("clever_")
            .context("invalid CLEVER ID")?
            .parse()?;
        let path = directory
            .join("instances")
            .join(format!("clever_{number}.json"));
        let instance: Value = serde_json::from_slice(&fs::read(&path)?)?;
        let evaluation = &instance["generated_evaluation"]["evaluation"];
        ensure!(
            evaluation["complete"] == true && evaluation["target_per_polarity"] == 20,
            "incomplete clever-dataset evaluation for {id}"
        );
        let _hint = ValueType::parse(string(evaluation, "lean_output_type_hint")?)?;
        let _declared_result = task_type.result_value_type()?;
        let mut cases = Vec::with_capacity(40);
        for (positive, key) in [(true, "positive"), (false, "negative")] {
            for row in evaluation[key]
                .as_array()
                .context("missing review evaluation cases")?
            {
                let arguments = row["inputs"]["items"]
                    .as_array()
                    .context("missing tagged arguments")?;
                let case_id = string(row, "case_id")?;
                let point = json!({"arguments":arguments,"output":row["candidate_output"]});
                let validation = match task_type.decode_point(arguments, &row["candidate_output"]) {
                    Ok(_) => Evidence::Pass {
                        receipt: n(format!("{}#{case_id}", path.display())),
                        evidence: n(
                            "clever-dataset standard-program output; Lean proof not required for sample generation",
                        ),
                    },
                    Err(error) => Evidence::Unknown {
                        reason: n(format!(
                            "task value type mismatch for {id} {case_id}: {error:#}"
                        )),
                    },
                };
                cases.push(ValidatedCase {
                    case: TestCase {
                        id: n(format!("review-{case_id}")),
                        positive,
                        input_output: n(serde_json::to_string(&point)?),
                    },
                    validation,
                });
            }
        }
        suites.insert(index, FixedInputs { cases });
    }
    Ok(suites)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn original_development_twenty_have_pinned_python_labels() -> Result<()> {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let root = repo.join("clever-improving/CleverDataset/StandardProgramTests/evaluation");
        let ids = (0..20).map(|i| format!("clever_{i}")).collect::<Vec<_>>();
        let roots = crate::datasets::RepositoryRoots::new(
            repo.join("clever/src/lean4/human_eval"),
            repo.join("clever-improving/CleverDataset/ImprovedMickey"),
            repo.join("verina/datasets/verina"),
        );
        let manifest =
            crate::datasets::load_repository_manifest(&roots, crate::types::Dataset::Clever, &ids)?;
        let task_types = manifest
            .tasks
            .iter()
            .map(|task| Ok((task.id.clone(), task.type_desc()?)))
            .collect::<Result<Vec<_>>>()?;
        let suites = load(&root, &task_types)?;
        assert_eq!(suites.len(), 20);
        let mut unknown = 0;
        for (index, suite) in suites {
            assert_eq!(suite.cases.len(), 40, "clever_{index}");
            assert_eq!(suite.cases.iter().filter(|c| c.case.positive).count(), 20);
            assert_eq!(suite.cases.iter().filter(|c| !c.case.positive).count(), 20);
            unknown += suite
                .cases
                .iter()
                .filter(|c| matches!(c.validation, Evidence::Unknown { .. }))
                .count();
            if index != 2 {
                assert!(
                    suite
                        .cases
                        .iter()
                        .all(|c| matches!(c.validation, Evidence::Pass { .. })),
                    "clever_{index}"
                );
            }
        }
        assert_eq!(
            unknown, 40,
            "only clever_2 Float-to-Rat mismatch is unsupported"
        );
        Ok(())
    }
}
