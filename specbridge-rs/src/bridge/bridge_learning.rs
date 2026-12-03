use super::*;

const MAX_LEARNING_POINTS: usize = 4;
const MAX_POINT_BYTES: usize = 2048;
const MAX_GROUNDING_BYTES: usize = 1200;

/// Only the training computable checker can mint this binding. Neither fixed
/// evaluation nor public test/repair feedback supplies it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct LearningBinding {
    public_sha256: String,
    candidate_sha256: String,
}

impl LearningBinding {
    pub(super) fn new(task: &PublicTask, candidate: &Candidate) -> Result<Self> {
        Ok(Self {
            public_sha256: json_sha256(task)?,
            candidate_sha256: json_sha256(candidate)?,
        })
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CheckedTrainingPoint {
    binding: LearningBinding,
    point: Point,
    expected_truth: bool,
    candidate_truth: bool,
    candidate_native_decide: bool,
}

impl CheckedTrainingPoint {
    pub(super) fn new(
        binding: LearningBinding,
        point: Point,
        expected_truth: bool,
        candidate_truth: bool,
        candidate_native_decide: bool,
    ) -> Result<Self> {
        ensure!(
            expected_truth != candidate_truth,
            "point is not a disagreement"
        );
        Ok(Self {
            binding,
            point,
            expected_truth,
            candidate_truth,
            candidate_native_decide,
        })
    }
}

fn checked_training_points(
    task: &PublicTask,
    candidate: &Candidate,
    feedback: &Feedback,
) -> Result<Vec<CheckedTrainingPoint>> {
    let Some(Evidence::Fail { receipt, .. }) = &feedback.computable else {
        return Ok(vec![]);
    };
    let Ok(transcript) = serde_json::from_str::<Value>(receipt.as_str()) else {
        return Ok(vec![]);
    };
    let binding = LearningBinding::new(task, candidate)?;
    let ids = [task.id().to_owned()];
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for row in transcript["disagreements"].as_array().into_iter().flatten() {
        let Ok(point) =
            serde_json::from_value::<CheckedTrainingPoint>(row["training_point"].clone())
        else {
            continue;
        };
        let literal = serde_json::to_string(&point.point)?;
        if point.binding != binding
            || point.expected_truth == point.candidate_truth
            || row["expected"].as_bool() != Some(point.expected_truth)
            || row["proved"].as_bool() != Some(point.candidate_truth)
            || row["point"] != serde_json::to_value(&point.point)?
            || row["reference"]["point_audit"]
                .as_str()
                .is_none_or(str::is_empty)
            || row["candidate_point_audit"]
                .as_str()
                .is_none_or(str::is_empty)
            || literal.len() > MAX_POINT_BYTES
            || task
                .type_desc()?
                .decode_point(&point.point.arguments, &point.point.output)
                .is_err()
            || validate_learned_text(&literal, &ids).is_err()
            || !seen.insert(literal)
        {
            continue;
        }
        result.push(point);
        if result.len() == MAX_LEARNING_POINTS {
            break;
        }
    }
    Ok(result)
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct GroundingResponse {
    rows: Vec<GroundingRow>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct GroundingRow {
    index: usize,
    truth: Option<bool>,
    public_basis: Option<String>,
    derivation: Option<String>,
}

impl GroundingResponse {
    fn validate(&self, task: &PublicTask, count: usize) -> Result<()> {
        ensure!(
            self.rows.len() == count,
            "return one grounding row per point"
        );
        let ids = [task.id().to_owned()];
        for (index, row) in self.rows.iter().enumerate() {
            ensure!(
                row.index == index,
                "grounding indices must match the supplied order"
            );
            match (&row.truth, &row.public_basis, &row.derivation) {
                (None, None, None) => (),
                (Some(_), Some(basis), Some(derivation)) => {
                    ensure!(
                        !basis.trim().is_empty() && task.natural_language().contains(basis),
                        "grounding must cite exact public wording"
                    );
                    for text in [basis, derivation] {
                        ensure!(
                            !text.trim().is_empty() && text.len() <= MAX_GROUNDING_BYTES,
                            "grounding text is empty or exceeds its budget"
                        );
                        validate_learned_text(text, &ids)?;
                    }
                }
                _ => {
                    anyhow::bail!("unresolved grounding requires null truth, basis, and derivation")
                }
            }
        }
        Ok(())
    }
}

/// This allowlist is the only semantic evidence serialized to the learner.
/// Expected truth is attributed to the public judge. The checker demonstrates
/// exact candidate behavior at that point within its recorded trust boundary.
#[derive(Serialize)]
pub(super) struct PublicLearningCounterexample {
    point: Point,
    public_expected_truth: bool,
    candidate_proposition_truth: bool,
    candidate_check: &'static str,
    public_basis: String,
    public_derivation: String,
    public_authority: &'static str,
}

fn admit_counterexamples(
    points: Vec<CheckedTrainingPoint>,
    grounding: GroundingResponse,
) -> Vec<PublicLearningCounterexample> {
    points
        .into_iter()
        .zip(grounding.rows)
        .filter_map(|(checked, row)| {
            let public_truth = row.truth?;
            (public_truth == checked.expected_truth).then_some(PublicLearningCounterexample {
                point: checked.point,
                public_expected_truth: public_truth,
                candidate_proposition_truth: checked.candidate_truth,
                candidate_check: if checked.candidate_native_decide {
                    "lean_native_decide"
                } else {
                    "lean"
                },
                public_basis: row.public_basis?,
                public_derivation: row.derivation?,
                public_authority: "public_model_judgment",
            })
        })
        .collect()
}

fn grounding_request(task: &PublicTask, points: &[CheckedTrainingPoint], contract: &str) -> Value {
    let points: Vec<_> = points
        .iter()
        .enumerate()
        .map(|(index, point)| json!({"index":index,"point":point.point}))
        .collect();
    json!({"public":task,"points":points,"grounding_contract":contract})
}

pub(super) fn learning_request(
    phase: Phase,
    task: &PublicTask,
    candidate: &Candidate,
    feedback: &Feedback,
    failed: &[&str],
    counterexamples: &[PublicLearningCounterexample],
    contract: &str,
) -> Value {
    json!({"phase":phase,"public":task,"candidate":candidate,"failed_channels":failed,
        "public_compiler_diagnostic":public_compiler_learning_evidence(feedback),
        "public_counterexamples":counterexamples,"learning_contract":contract})
}

impl BridgeAdapter {
    pub(super) async fn public_learning_counterexamples(
        &self,
        task: &PublicTask,
        candidate: &Candidate,
        feedback: &Feedback,
    ) -> Result<Vec<PublicLearningCounterexample>> {
        let points = checked_training_points(task, candidate, feedback)?;
        if points.is_empty() {
            return Ok(vec![]);
        }
        let contract = super::super::common::PromptLibrary::new(&self.runtime.project)
            .load("rust_bridge_public_learning_grounding");
        let grounding = match contract {
            Ok(contract) => self.runtime.ask_rig_validated(
                "public_learning_grounding",
                "determine each point's expected truth from public wording alone",
                r#"{"rows":[{"index":0,"truth":true|false|null,"public_basis":"exact public quote"|null,"derivation":"public point reasoning"|null}]}"#,
                grounding_request(task, &points, &contract),
                |response: &GroundingResponse| response.validate(task, points.len()),
            ).await,
            Err(error) => Err(error),
        };
        let binding = LearningBinding::new(task, candidate)?;
        let admitted = grounding.as_ref().map_or_else(
            |_| vec![],
            |response| {
                points
                    .iter()
                    .zip(&response.rows)
                    .map(|(point, row)| row.truth == Some(point.expected_truth))
                    .collect::<Vec<_>>()
            },
        );
        // Preserve the public check, rejected rows and request failures locally.
        // Evaluator transcripts and their paths never enter either model payload.
        let audit = json!({"schema":"bridge-public-learning-grounding/v1","binding":binding,
            "point_sha256":points.iter().map(|point| json_sha256(&point.point)).collect::<Result<Vec<_>>>()?,
            "computable_receipt_sha256":match &feedback.computable {
                Some(Evidence::Fail { receipt, .. }) => Some(sha256(receipt.as_str().as_bytes())?),
                _ => None,
            },
            "public_grounding":grounding.as_ref().ok(),"admitted":admitted,
            "error":grounding.as_ref().err().map(|error| format!("{error:#}"))});
        crate::runtime::circuit::atomic_json(
            &self
                .runtime
                .work
                .join("public-learning-grounding")
                .join(format!("{}.json", json_sha256(&audit)?)),
            &audit,
        )?;
        Ok(grounding.map_or_else(
            |_| vec![],
            |grounding| admit_counterexamples(points, grounding),
        ))
    }
}

#[cfg(test)]
#[path = "bridge_learning_tests.rs"]
mod tests;
