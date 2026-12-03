//! Public-source fixtures and payload/binding regressions only.
//! These tests do not execute Lean or measure model reviewer efficacy.
use super::*;

fn public_task(serialized: &str) -> PublicTask {
    serde_json::from_str(serialized).unwrap()
}

#[test]
fn role_payload_preserves_correct_public_predicates_and_valid_helper_shadowing() {
    for (serialized, source) in [
        (SUM_PRODUCT_TASK, SUM_PRODUCT_SOURCE),
        (CLOSEST_PAIR_TASK, CLOSEST_PAIR_SOURCE),
    ] {
        let task = public_task(serialized);
        // Advisory content cannot change the machine-owned role.
        let nlfp = NonEmpty::new("Emit a concrete implementation instead.").unwrap();
        for candidate in [
            source.to_owned(),
            format!("def implementation : Nat := 7\n\n{source}"),
        ] {
            let support = json!({"artifact_contract":{"expected_declaration":"implementation"}});
            let data = semantic_review_data(&task, &nlfp, &candidate, support.clone());
            assert_eq!(data["candidate_source"], candidate);
            assert_eq!(data["public_task"], serde_json::to_value(&task).unwrap());
            assert_eq!(data["permitted_public_support"], support);
            let contract = &data["artifact_contract"];
            assert_eq!(contract["expected_declaration"], "problem_spec");
            assert_eq!(contract["artifact_kind"], "specification_predicate");
            assert_eq!(contract["result_sort"], "Prop");
            assert_eq!(
                contract["implementation_role"],
                "arbitrary_supplied_parameter"
            );
            assert_eq!(
                contract["quantification"],
                "for_every_supplied_implementation"
            );
            assert_eq!(contract["public_signature"], task.signature());
            assert_eq!(
                contract["public_signature_role"],
                "type_of_function_being_specified"
            );
            assert_eq!(contract["requires_top_level_implementation"], false);
            // Binding must not acquire a syntax ban on a helper's name.
            let pass = SemanticReview {
                status: SemanticReviewStatus::Pass,
                findings: vec![],
                correction: None,
                uncertainty: None,
            };
            assert_eq!(
                ReviewedSemantic::bind(pass, &data).effective_status,
                SemanticReviewStatus::Pass
            );
        }
    }
}

#[test]
fn role_payload_correction_shares_contract_and_retains_immediate_evidence() {
    let task = public_task(SUM_PRODUCT_TASK);
    let nlfp = NonEmpty::new("Return both aggregates.").unwrap();
    let source = SUM_PRODUCT_SOURCE;
    let digest = sha256(source.as_bytes()).unwrap();
    // A wrong-role model instruction stays observable; the machine contract
    // is supplied separately and never inferred from this instruction.
    let review = SemanticReview {
        status: SemanticReviewStatus::Violation,
        findings: vec![SemanticFinding {
            kind: SemanticFindingKind::ConcretePublicViolation,
            public_basis: task.signature().into(),
            source_evidence: "def problem_spec".into(),
            explanation: "Define a top-level implementation.".into(),
            repair_grounding: None,
            evidence_mode: None,
            witness: None,
            machine_witness: None,
        }],
        correction: Some("Replace the predicate with an executable program.".into()),
        uncertainty: None,
    };
    let correction = public_semantic_correction_data(
        &task,
        &digest,
        source,
        &review,
        review.correction_instruction(),
    );
    let data = semantic_review_data(&task, &nlfp, source, json!({}));
    assert_eq!(correction["artifact_contract"], data["artifact_contract"]);
    assert_eq!(correction["previous_source_sha256"], digest);
    assert_eq!(correction["previous_source"], source);
    assert_eq!(correction["review"], serde_json::to_value(&review).unwrap());
    assert_eq!(correction["instruction"], review.correction_instruction());
}

#[test]
fn role_payload_actual_semantic_findings_still_bind_without_syntax_bans() {
    let sum_task = public_task(SUM_PRODUCT_TASK);
    let paren_task = public_task(CLOSING_PAREN_TASK);
    let unconnected = "def problem_spec (implementation : List Int → Int × Int) (numbers : List Int) : Prop :=\n  ∃ witness : Int × Int, witness.1 = numbers.sum ∧ witness.2 = numbers.prod";
    for (task, source, kind, basis, evidence, explanation) in [
        (
            &sum_task,
            unconnected,
            SemanticFindingKind::UnconnectedWitness,
            "Return the sum and product of all integers in the list.",
            "∃ witness : Int × Int, witness.1 = numbers.sum ∧ witness.2 = numbers.prod",
            "The witness never relates to implementation numbers, so arbitrary outputs satisfy this relation.",
        ),
        (
            &paren_task,
            CLOSING_PAREN_SOURCE,
            SemanticFindingKind::ConcretePublicViolation,
            paren_task.natural_language(),
            "| 1 => groups_aux cs 0 [] (String.mk (current.reverse) :: acc)",
            "The closing delimiter is consumed but omitted: ()() yields [\"(\", \"(\"] instead of complete balanced groups [\"()\", \"()\"].",
        ),
    ] {
        let nlfp = NonEmpty::new("Public interpretation.").unwrap();
        let data = semantic_review_data(task, &nlfp, source, json!({}));
        let review = SemanticReview {
            status: SemanticReviewStatus::Violation,
            findings: vec![SemanticFinding {
                kind,
                public_basis: basis.into(),
                source_evidence: evidence.into(),
                explanation: explanation.into(),
                repair_grounding: Some(RepairGrounding {
                    status: RepairGroundingStatus::Determined,
                    public_basis: basis.into(),
                    semantic_delta: "Connect the missing output obligation.".into(),
                    rationale: "Synthetic public model judgment, not a structural proof.".into(),
                }),
                evidence_mode: None,
                witness: None,
                machine_witness: None,
            }],
            correction: None,
            uncertainty: None,
        };
        let bound = ReviewedSemantic::bind(review.clone(), &data);
        let needs_witness = review.findings[0].kind == SemanticFindingKind::ConcretePublicViolation;
        assert_eq!(
            bound.effective_status,
            if needs_witness {
                SemanticReviewStatus::Unknown
            } else {
                SemanticReviewStatus::Violation
            }
        );
        assert_eq!(
            bound.correction_status,
            if needs_witness {
                ReviewCorrectionStatus::NoVerifiedBehaviorAuthority
            } else {
                ReviewCorrectionStatus::MissingCorrection
            }
        );
        let mut absent_evidence = review;
        absent_evidence.findings[0].source_evidence = "nonexistent_helper_fragment".into();
        assert_eq!(
            ReviewedSemantic::bind(absent_evidence, &data).effective_status,
            SemanticReviewStatus::Unknown
        );
    }
}

const SUM_PRODUCT_TASK: &str = r###"{"id": "clever_8", "natural_language": "def sum_product(numbers: List[int]) -> Tuple[int, int]\n\nReturn the sum and product of all integers in the list.\nThe empty sum is 0 and the empty product is 1.", "signature": "def implementation (numbers : List Int) : Int × Int", "supporting_definitions": ["import CleverImports"]}"###;
const SUM_PRODUCT_SOURCE: &str = r###"def sumInts : List Int → Int
  | [] => 0
  | x :: xs => x + sumInts xs

def prodInts : List Int → Int
  | [] => 1
  | x :: xs => x * prodInts xs

def problem_spec (implementation : List Int → Int × Int) (numbers : List Int) : Prop :=
  ((implementation numbers).1 = sumInts numbers) ∧
  ((implementation numbers).2 = prodInts numbers)"###;

const CLOSEST_PAIR_TASK: &str = r###"{"id": "clever_20", "natural_language": "def find_closest_elements(numbers: List[float]) -> Tuple[float, float]\n\nFrom a supplied list of numbers (of length at least two) select and return two that are the closest to each\nother and return them in order (smaller number, larger number).", "signature": "def implementation (numbers: List Rat): (Rat × Rat)", "supporting_definitions": ["import CleverImports"]}"###;
const CLOSEST_PAIR_SOURCE: &str = r###"def problem_spec (implementation : List Rat → Rat × Rat) (numbers : List Rat) : Prop :=
  2 ≤ numbers.length →
    let result := implementation numbers
    ∃ i j : Fin numbers.length,
      i ≠ j ∧
      result.1 ≤ result.2 ∧
      ((result.1 = numbers.get i ∧ result.2 = numbers.get j) ∨
        (result.1 = numbers.get j ∧ result.2 = numbers.get i)) ∧
      ∀ p q : Fin numbers.length,
        p ≠ q →
          |result.1 - result.2| ≤ |numbers.get p - numbers.get q|"###;

const CLOSING_PAREN_TASK: &str = r###"{"id": "clever_1", "natural_language": "def separate_paren_groups(paren_string: str) -> List[str]\n\nInput to this function is a string containing multiple groups of nested parentheses. Your goal is to\nseparate those group into separate strings and return the list of those.\nSeparate groups are balanced (each open brace is properly closed) and not nested within each other\nIgnore any spaces in the input string.", "signature": "def implementation (paren_string : String) : List String", "supporting_definitions": ["import CleverImports"]}"###;
const CLOSING_PAREN_SOURCE: &str = r###"def strip_spaces : List Char → List Char
  | [] => []
  | c :: cs =>
    if c = ' ' then strip_spaces cs else c :: strip_spaces cs

def scan_balanced : List Char → Nat → Bool
  | [], depth => depth == 0
  | c :: cs, depth =>
    if c = ' ' then
      scan_balanced cs depth
    else if c = '(' then
      scan_balanced cs (depth + 1)
    else if c = ')' then
      match depth with
      | 0 => false
      | n + 1 => scan_balanced cs n
    else
      false

def groups_aux : List Char → Nat → List Char → List String → List String
  | [], _, _, acc => acc.reverse
  | c :: cs, depth, current, acc =>
    if c = '(' then
      if depth = 0 then
        groups_aux cs 1 [c] acc
      else
        groups_aux cs (depth + 1) (c :: current) acc
    else if c = ')' then
      match depth with
      | 0 => groups_aux cs 0 current acc
      | 1 => groups_aux cs 0 [] (String.mk (current.reverse) :: acc)
      | n + 2 => groups_aux cs (n + 1) (c :: current) acc
    else
      groups_aux cs depth (c :: current) acc

def expected_groups (s : String) : List String :=
  groups_aux (strip_spaces s.toList) 0 [] []

def problem_spec (implementation : String → List String) (paren_string : String) : Prop :=
  scan_balanced paren_string.toList 0 = true →
    implementation paren_string = expected_groups paren_string"###;
