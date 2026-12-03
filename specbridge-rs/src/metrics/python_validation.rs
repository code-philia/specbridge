//! Python executable-validation metric contract.
//!
//! The checker is generated from the candidate Lean specification and is run
//! against fixed typed input/output cases. Python agreement is behavioral
//! evidence, not a proof of the Lean specification.
use crate::method::domain::NonEmpty;
use crate::method::workflow::Evidence;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task_id: String,
    pub candidate_specification: String,
    pub checker_source: String,
    pub cases: Vec<CaseInput>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseInput {
    pub case_id: String,
    pub positive: bool,
    /// JSON object containing the typed arguments and expected output.
    pub input_output: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseStatus {
    Pass,
    Fail,
    Unknown,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseOutput {
    pub case_id: String,
    pub positive: bool,
    pub accepted: Option<bool>,
    pub status: CaseStatus,
    pub error: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Output {
    pub task_id: String,
    pub cases: Vec<CaseOutput>,
    pub status: CaseStatus,
    pub receipt: String,
}

impl Output {
    pub fn from_legacy(
        task_id: impl Into<String>,
        checked: Vec<serde_json::Value>,
        unresolved: Vec<serde_json::Value>,
        mismatch: Option<serde_json::Value>,
        receipt: impl Into<String>,
    ) -> Self {
        let mut cases = Vec::new();
        for value in checked {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["positive"].as_bool().unwrap_or(false),
                accepted: value["accepted"].as_bool(),
                status: CaseStatus::Pass,
                error: None,
            });
        }
        for value in unresolved {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["positive"].as_bool().unwrap_or(false),
                accepted: value["accepted"].as_bool(),
                status: CaseStatus::Unknown,
                error: value["error"].as_str().map(str::to_owned),
            });
        }
        if let Some(value) = &mismatch {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["expected"].as_bool().unwrap_or(false),
                accepted: value["accepted"].as_bool(),
                status: CaseStatus::Fail,
                error: Some("checker disagreed with expected polarity".to_owned()),
            });
        }
        let status = if mismatch.is_some() {
            CaseStatus::Fail
        } else if cases
            .iter()
            .any(|case| matches!(case.status, CaseStatus::Unknown))
        {
            CaseStatus::Unknown
        } else {
            CaseStatus::Pass
        };
        Self {
            task_id: task_id.into(),
            cases,
            status,
            receipt: receipt.into(),
        }
    }

    pub fn into_evidence(self) -> Evidence {
        let receipt = NonEmpty::new(self.receipt).expect("validation receipt is non-empty");
        match self.status {
            CaseStatus::Pass => Evidence::Pass {
                receipt,
                evidence: NonEmpty::new(format!(
                    "all {} Python validation cases passed",
                    self.cases.len()
                ))
                .unwrap(),
            },
            CaseStatus::Fail => Evidence::Fail {
                receipt,
                evidence: NonEmpty::new("Python validation disagreed with a fixed case".to_owned())
                    .unwrap(),
            },
            CaseStatus::Unknown => Evidence::Unknown {
                reason: NonEmpty::new("Python validation has unresolved cases".to_owned()).unwrap(),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn output_preserves_case_level_results() {
        let output: Output = serde_json::from_value(serde_json::json!({
            "task_id": "clever_0",
            "cases": [{"case_id":"positive-0","positive":true,"accepted":true,"status":"pass","error":null}],
            "status": "pass",
            "receipt": "checker.json"
        })).unwrap();
        assert_eq!(output.cases.len(), 1);
        assert!(matches!(output.into_evidence(), Evidence::Pass { .. }));
    }
}
