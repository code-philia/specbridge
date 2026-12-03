//! Lean proof-validation metric contract.
//!
//! Each case is an exact proposition about one immutable input/output pair.
//! `proved = false` means proof search/checking did not establish the goal; it
//! is not automatically a semantic counterexample. Infrastructure failures
//! are represented separately.
use crate::method::domain::NonEmpty;
use crate::method::workflow::Evidence;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub task_id: String,
    pub candidate_specification: String,
    pub cases: Vec<CaseInput>,
    pub support: Vec<String>,
    pub proof_timeout_seconds: u64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseInput {
    pub case_id: String,
    pub positive: bool,
    pub proposition: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseStatus {
    Proved,
    Unproved,
    Unknown,
    InfrastructureError,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseOutput {
    pub case_id: String,
    pub positive: bool,
    pub status: CaseStatus,
    pub proof_receipt: Option<String>,
    pub diagnostic: Option<String>,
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
        disagreements: Vec<serde_json::Value>,
        receipt: impl Into<String>,
    ) -> Self {
        let mut cases = Vec::new();
        for value in checked {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["expected"].as_bool().unwrap_or(false),
                status: CaseStatus::Proved,
                proof_receipt: value["candidate_checked"].as_str().map(str::to_owned),
                diagnostic: None,
            });
        }
        for value in unresolved {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["positive"].as_bool().unwrap_or(false),
                status: CaseStatus::Unknown,
                proof_receipt: None,
                diagnostic: value["reason"].as_str().map(str::to_owned),
            });
        }
        for value in disagreements {
            cases.push(CaseOutput {
                case_id: value["case_id"].as_str().unwrap_or("unknown").to_owned(),
                positive: value["expected"].as_bool().unwrap_or(false),
                status: CaseStatus::Unproved,
                proof_receipt: None,
                diagnostic: Some(
                    "candidate proposition disagreed with the expected label".to_owned(),
                ),
            });
        }
        let status = if cases
            .iter()
            .any(|case| matches!(case.status, CaseStatus::Unproved))
        {
            CaseStatus::Unproved
        } else if cases
            .iter()
            .any(|case| matches!(case.status, CaseStatus::Unknown))
        {
            CaseStatus::Unknown
        } else {
            CaseStatus::Proved
        };
        Self {
            task_id: task_id.into(),
            cases,
            status,
            receipt: receipt.into(),
        }
    }

    pub fn into_evidence(self) -> Evidence {
        let receipt = NonEmpty::new(self.receipt).expect("proof receipt is non-empty");
        match self.status {
            CaseStatus::Proved => Evidence::Pass {
                receipt,
                evidence: NonEmpty::new(format!(
                    "{} concrete Lean proof obligations passed",
                    self.cases.len()
                ))
                .unwrap(),
            },
            CaseStatus::Unproved => Evidence::Unknown {
                reason: NonEmpty::new(
                    "Lean proof search did not establish every obligation".to_owned(),
                )
                .unwrap(),
            },
            CaseStatus::Unknown => Evidence::Unknown {
                reason: NonEmpty::new("Lean proof validation remains UNKNOWN".to_owned()).unwrap(),
            },
            CaseStatus::InfrastructureError => Evidence::InfrastructureError {
                reason: NonEmpty::new("Lean proof validation infrastructure failed".to_owned())
                    .unwrap(),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unproved_is_not_a_fail() {
        let output: Output = serde_json::from_value(serde_json::json!({
            "task_id":"clever_0", "cases":[], "status":"unproved", "receipt":"proof.json"
        }))
        .unwrap();
        assert!(matches!(output.into_evidence(), Evidence::Unknown { .. }));
    }
}
