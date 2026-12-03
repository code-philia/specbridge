use super::*;
use crate::datasets::{ValidatedPublicManifest, lean};
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);
struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "nlspec-public-adapter-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn roots(&self) -> RepositoryRoots {
        RepositoryRoots::new(&self.0, &self.0, &self.0)
    }
    fn original(&self, number: u16, source: &str) {
        fs::write(self.0.join(format!("problem_{number}.lean")), source).unwrap();
    }
    fn improved(&self, number: u16, source: &str) {
        fs::write(self.0.join(format!("Problem{number}.lean")), source).unwrap();
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

// Sanitized structural fixtures, not benchmark rows or evaluation results.
const ORIGINAL: &str = r#"import Imports.AllImports
-- start_def problem_details
/--
function_signature: "def sample(x: int) -> int"
docstring: |
    Public fixture prose.
    Keep this second line.
test_cases:
  - expected_output: PRIVATE_EXPECTED_SENTINEL
-/
-- end_def problem_details
-- start_def problem_spec
def problem_spec
(impl : Int → Int)
(x : Int) :=
let PRIVATE_SPEC_SENTINEL := True;
∃ result, impl x = result ∧ PRIVATE_SPEC_SENTINEL
-- end_def problem_spec
-- start_def implementation_signature
def implementation (x : Int) : Int :=
-- end_def implementation_signature
-- start_def implementation
PRIVATE_CANONICAL_SENTINEL
-- end_def implementation
"#;

const IMPROVED: &str = r#"import CleverImports
import CleverDataset.proved.problem_0
/-
Function: def revised(x: int) -> int

Public revised prose.
-/
namespace P000
namespace Spec
def problem_spec (impl : Int → Int) (x : Int) : Prop := PRIVATE_SPEC_SENTINEL
end Spec
namespace Impl
-- def implementation (fake : String) : String := PRIVATE_FAKE_SENTINEL
def implementation (x : Int) : Int := PRIVATE_CANONICAL_SENTINEL
end Impl
namespace Proof
def secret : String := "PRIVATE_PROOF_SENTINEL"
end Proof
end P000
"#;

fn ids(values: &[&str]) -> Vec<String> {
    values.iter().map(|id| (*id).into()).collect()
}

#[test]
fn original_projection_preserves_public_text_header_and_support_only() {
    let fixture = Fixture::new();
    fixture.original(0, ORIGINAL);
    let manifest =
        load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"])).unwrap();
    let task = &manifest.tasks[0];
    assert_eq!(task.signature, "def implementation (x : Int) : Int");
    assert_eq!(
        task.natural_language,
        "def sample(x: int) -> int\n\"\"\"Public fixture prose.\nKeep this second line.\"\"\""
    );
    assert_eq!(task.support_definitions, ["import Imports.AllImports"]);
    assert_eq!(manifest.source_revision, "unverified-local-files");
    assert!(
        !serde_json::to_string(&manifest)
            .unwrap()
            .contains("PRIVATE_")
    );
    assert!(ValidatedPublicManifest::try_from(manifest).is_ok());
}

#[test]
fn improved_projection_masks_fake_headers_and_removes_proved_imports() {
    let fixture = Fixture::new();
    fixture.improved(0, IMPROVED);
    let manifest = load_repository_manifest(
        &fixture.roots(),
        Dataset::CleverImproved,
        &ids(&["clever_0"]),
    )
    .unwrap();
    let task = &manifest.tasks[0];
    assert_eq!(task.signature, "def implementation (x : Int) : Int");
    assert_eq!(task.support_definitions, ["import CleverImports"]);
    assert_eq!(
        task.natural_language,
        "def revised(x: int) -> int\n\nPublic revised prose."
    );
    let json = serde_json::to_string(&manifest).unwrap();
    for marker in ["PRIVATE_", "problem_spec", "proved.problem_", "secret"] {
        assert!(!json.contains(marker));
    }
}

#[test]
fn strict_cohort_order_and_official_source_swap() {
    let fixture = Fixture::new();
    fixture.original(129, &ORIGINAL.replace("Public fixture", "Split fixture"));
    fixture.original(125, &ORIGINAL.replace("Public fixture", "Path fixture"));
    let manifest = load_repository_manifest(
        &fixture.roots(),
        Dataset::Clever,
        &ids(&["clever_129", "clever_125"]),
    )
    .unwrap();
    assert_eq!(
        manifest
            .tasks
            .iter()
            .map(|task| task.id.as_str())
            .collect::<Vec<_>>(),
        ["clever_129", "clever_125"]
    );
    assert!(manifest.tasks[0].natural_language.contains("Path fixture"));
    assert!(manifest.tasks[1].natural_language.contains("Split fixture"));
}

#[test]
fn missing_duplicate_malformed_ids_never_produce_partial_cohorts() {
    let fixture = Fixture::new();
    fixture.original(0, ORIGINAL);
    for requested in [
        vec![],
        ids(&["clever_0", "clever_1"]),
        ids(&["clever_0", "clever_0"]),
        ids(&["clever_00"]),
        ids(&[" clever_0"]),
        ids(&["clever_../0"]),
        ids(&["verina_basic_1"]),
    ] {
        assert!(
            load_repository_manifest(&fixture.roots(), Dataset::Clever, &requested).is_err(),
            "{requested:?}"
        );
    }
}

#[test]
fn source_errors_and_contract_mismatches_are_not_silently_dropped() {
    let fixture = Fixture::new();
    for bad in [
        ORIGINAL.replace("(impl : Int → Int)", "(impl : Int → Bool)"),
        ORIGINAL.replace("(x : Int) :=", "(x : Bool) :="),
        ORIGINAL.replace("(x : Int) :=", ":="),
        ORIGINAL.replace(
            "def implementation (x : Int) : Int :=",
            "def implementation (x : Int) : Int := PRIVATE_CANONICAL_SENTINEL",
        ),
        ORIGINAL.replace("-- end_def problem_details", "-- end_def other"),
        ORIGINAL.replace("docstring: |", "unknown: |"),
        ORIGINAL.replace(
            "function_signature:",
            "function_signature: duplicate\nfunction_signature:",
        ),
        ORIGINAL.replace("Public fixture prose.", "problem_spec PRIVATE_LEAK"),
        ORIGINAL.replace("Int", "LocalSupportType"),
        ORIGINAL.replace("import Imports.AllImports", ""),
        ORIGINAL.replace(
            "def implementation (x : Int) : Int :=",
            "def extra : Int := 42\ndef implementation (x : Int) : Int :=",
        ),
        ORIGINAL.replace("import Imports.AllImports", "import SecretOracle"),
        format!("{ORIGINAL}\n/- unterminated"),
        format!(
            "{ORIGINAL}\n-- start_def problem_details\n/-- extra -/\n-- end_def problem_details"
        ),
    ] {
        fixture.original(0, &bad);
        assert!(
            load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"]))
                .is_err(),
            "accepted bad original: {bad}"
        );
    }
}

#[test]
fn improved_rejects_ambiguous_namespaces_declarations_and_type_changes() {
    let fixture = Fixture::new();
    for bad in [
        IMPROVED.replace("(impl : Int → Int)", "(impl : Int → Bool)"),
        IMPROVED
            .replace("namespace P000", "namespace P001")
            .replace("end P000", "end P001"),
        IMPROVED.replace(
            "end Impl",
            "def implementation (y : Int) : Int := y\nend Impl",
        ),
        IMPROVED.replace("end P000", "end Other"),
        IMPROVED.replace("Int", "PrivateAlias"),
        IMPROVED.replace(
            "(x : Int) : Int := PRIVATE_CANONICAL_SENTINEL",
            "{x : Int} : Int := PRIVATE_CANONICAL_SENTINEL",
        ),
    ] {
        fixture.improved(0, &bad);
        assert!(
            load_repository_manifest(
                &fixture.roots(),
                Dataset::CleverImproved,
                &ids(&["clever_0"])
            )
            .is_err(),
            "accepted bad Improved: {bad}"
        );
    }
}

#[test]
fn improved_fallback_is_explicit_original_public_metadata_only() {
    let fixture = Fixture::new();
    fixture.improved(0, &IMPROVED.replace("Function:", "Not public:"));
    assert!(
        load_repository_manifest(
            &fixture.roots(),
            Dataset::CleverImproved,
            &ids(&["clever_0"])
        )
        .is_err()
    );
    fixture.original(0, ORIGINAL);
    let manifest = load_repository_manifest(
        &fixture.roots(),
        Dataset::CleverImproved,
        &ids(&["clever_0"]),
    )
    .unwrap();
    assert!(
        manifest.tasks[0]
            .natural_language
            .contains("Keep this second line.")
    );
    assert!(
        !serde_json::to_string(&manifest)
            .unwrap()
            .contains("PRIVATE_")
    );
}

#[test]
fn verina_is_typed_unsupported_without_reading_unclassified_sources() {
    let fixture = Fixture::new();
    let error = load_repository_manifest(
        &fixture.roots(),
        Dataset::VerinaOriginal,
        &ids(&["verina_advanced_1"]),
    )
    .unwrap_err();
    assert_eq!(
        error.downcast_ref::<Unsupported>().unwrap().dataset,
        Dataset::VerinaOriginal
    );
}

#[test]
fn malformed_utf8_and_oversized_files_fail() {
    let fixture = Fixture::new();
    let path = fixture.0.join("problem_0.lean");
    fs::write(&path, [0xff]).unwrap();
    assert!(
        load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"])).is_err()
    );
    let file = fs::File::create(path).unwrap();
    file.set_len(MAX_MANIFEST_BYTES + 1).unwrap();
    assert!(
        load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"])).is_err()
    );
}

#[test]
fn balanced_types_equation_headers_and_comment_masking() {
    let declaration = lean::declaration("noncomputable def implementation (grid : List (List Nat)) (k : Nat) : (List Nat × Option Int)\n | _ => PRIVATE_BODY", "implementation").unwrap();
    assert!(
        declaration
            .header
            .starts_with("noncomputable def implementation")
    );
    assert_eq!(declaration.binders.len(), 2);
    assert!(!declaration.header.contains("PRIVATE_BODY"));
    assert!(lean::function_type(&declaration).is_ok());
    assert_eq!(
        lean::parse_type("(Int × Int)").unwrap(),
        lean::parse_type("Int × Int").unwrap()
    );
    for bad in [
        "",
        "List",
        "Int Int",
        "(Int",
        "PrivateAlias",
        "Nat := hidden",
    ] {
        assert!(lean::parse_type(bad).is_err());
    }
    let masked = lean::lex(
        "/- outer /- nested -/ def hidden -/\n\"def fake\"\n-- def fake\ndef actual := 'x'",
    )
    .unwrap();
    assert!(!masked.code.contains("hidden"));
    assert!(!masked.code.contains("fake"));
    assert!(masked.code.contains("def actual"));
}

#[test]
fn unified_types_cover_codec_values_and_reject_type_only_contracts() {
    for typ in [
        "Nat",
        "Int",
        "Rat",
        "Bool",
        "Char",
        "String",
        "Unit",
        "Float",
        "UInt8",
        "Fin 8",
        "HashMap Nat (List UInt8)",
        "Std.HashMap String Float",
        "Prod Int Nat",
        "Option (Array Float)",
    ] {
        let implementation = lean::declaration(
            &format!("def implementation (x : {typ}) : {typ} := x"),
            "implementation",
        )
        .unwrap();
        let spec = lean::declaration(
            &format!("def problem_spec (f : {typ} → {typ}) (x : {typ}) : Prop := True"),
            "problem_spec",
        )
        .unwrap();
        lean::check_contract(&implementation, &spec).unwrap();
    }
    let arrow_implementation = lean::declaration(
        "def implementation : Nat → Nat := fun x => x",
        "implementation",
    )
    .unwrap();
    let arrow_spec = lean::declaration(
        "def problem_spec (f : Nat → Nat) (x : Nat) : Prop := True",
        "problem_spec",
    )
    .unwrap();
    lean::check_contract(&arrow_implementation, &arrow_spec).unwrap();
    assert_eq!(
        lean::parse_type("Int × Nat").unwrap(),
        lean::Type::Product {
            left: Box::new(lean::parse_type("Int").unwrap()),
            right: Box::new(lean::parse_type("Nat").unwrap()),
        }
    );
    for typ in ["Set Nat", "Prop", "Type", "Map Nat Int"] {
        let declaration = lean::declaration(
            &format!("def implementation (x : {typ}) : Nat := 0"),
            "implementation",
        )
        .unwrap();
        assert!(lean::function_type(&declaration).is_err(), "{typ}");
    }
}

#[test]
fn direct_namespace_targets_reject_nested_decoys_and_keep_helpers() {
    let fixture = Fixture::new();
    for (start, end) in [
        ("namespace Impl", "end Impl"),
        ("namespace Spec", "end Spec"),
    ] {
        let bad = IMPROVED
            .replace(start, &format!("{start}\nnamespace Decoy"))
            .replace(end, &format!("end Decoy\n{end}"));
        fixture.improved(0, &bad);
        assert!(
            load_repository_manifest(
                &fixture.roots(),
                Dataset::CleverImproved,
                &ids(&["clever_0"])
            )
            .is_err()
        );
    }
    fixture.improved(0, &IMPROVED.replace("namespace Impl", "namespace Impl\ndef helper (x : Int) : Int := x\nnamespace Decoy\ndef implementation (x : String) : String := x\nend Decoy"));
    assert!(
        load_repository_manifest(
            &fixture.roots(),
            Dataset::CleverImproved,
            &ids(&["clever_0"])
        )
        .is_ok()
    );
}

#[test]
fn type_rebindings_and_unsupported_environments_fail_closed() {
    let fixture = Fixture::new();
    for command in [
        "abbrev Int := Nat",
        "def Int := Nat",
        "axiom Int : Type",
        "opaque Int : Type",
        "constant Int : Type",
        "def\nInt := Nat",
        "variable (Int : Type)",
        "notation \"Int\" => Nat",
        "open Other",
        "local notation \"Int\" => Nat",
        "scoped notation \"Int\" => Nat",
    ] {
        for scope in ["namespace P000", "namespace Spec", "namespace Impl"] {
            fixture.improved(0, &IMPROVED.replace(scope, &format!("{scope}\n{command}")));
            assert!(
                load_repository_manifest(
                    &fixture.roots(),
                    Dataset::CleverImproved,
                    &ids(&["clever_0"])
                )
                .is_err(),
                "{scope}: {command}"
            );
        }
        fixture.original(
            0,
            &ORIGINAL.replace(
                "-- start_def problem_spec",
                &format!("{command}\n-- start_def problem_spec"),
            ),
        );
        assert!(
            load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"]))
                .is_err(),
            "{command}"
        );
    }
    for name in ["Int", "Nat", "List", "HashMap", "some", "true", "Prod"] {
        fixture.improved(
            0,
            &IMPROVED.replace("(x : Int)", &format!("({name} : Int)")),
        );
        assert!(
            load_repository_manifest(
                &fixture.roots(),
                Dataset::CleverImproved,
                &ids(&["clever_0"])
            )
            .is_err(),
            "{name}"
        );
    }
}

#[test]
fn spec_result_requires_prop_and_legacy_inference_is_restricted() {
    let fixture = Fixture::new();
    for output in ["Nat", "Bool", "Type", "Int → Prop"] {
        fixture.improved(
            0,
            &IMPROVED.replace(
                ": Prop := PRIVATE_SPEC_SENTINEL",
                &format!(": {output} := 0"),
            ),
        );
        assert!(
            load_repository_manifest(
                &fixture.roots(),
                Dataset::CleverImproved,
                &ids(&["clever_0"])
            )
            .is_err()
        );
        fixture.original(
            0,
            &ORIGINAL.replace("(x : Int) :=", &format!("(x : Int) : {output} :=")),
        );
        assert!(
            load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"]))
                .is_err()
        );
    }
    fixture.original(
        0,
        &ORIGINAL.replace(
            "let PRIVATE_SPEC_SENTINEL := True;\n∃ result, impl x = result ∧ PRIVATE_SPEC_SENTINEL",
            "0",
        ),
    );
    assert!(
        load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"])).is_err()
    );
}

#[test]
fn header_literals_are_rejected_and_apostrophe_identifiers_are_preserved() {
    for typ in [
        "Nat 'z'",
        "Nat \"hidden\"",
        "Nat 'λ'",
        r#"Nat '\\n'"#,
        r#"Nat "escaped\\\"quote""#,
    ] {
        assert!(
            lean::declaration(
                &format!("def implementation (x : {typ}) : Nat := 0"),
                "implementation"
            )
            .is_err(),
            "{typ}"
        );
    }
    let declaration = lean::declaration(
        "def implementation (numbers'a' : List Nat) : List Nat := numbers'a'",
        "implementation",
    )
    .unwrap();
    assert_eq!(declaration.binders[0].0, "numbers'a'");
    assert!(declaration.header.contains("numbers'a'"));
    assert!(lean::function_type(&declaration).is_ok());
    let lexed = lean::lex("'λ' \"x\" numbers'a'").unwrap();
    assert_eq!(lexed.literal_spans.len(), 2);
    assert!(lexed.code.contains("numbers'a'"));
}

#[tokio::test]
async fn asynchronous_loader_uses_same_native_projection() {
    let fixture = Fixture::new();
    fixture.original(0, ORIGINAL);
    let loader = RepositoryTaskLoader::new(fixture.roots());
    let tasks = loader
        .load_public_tasks(Dataset::Clever, ids(&["clever_0"]))
        .await
        .unwrap();
    assert_eq!(
        tasks,
        loader
            .load_manifest(Dataset::Clever, &ids(&["clever_0"]))
            .unwrap()
            .tasks
    );
}

#[test]
fn validated_wrapper_rejects_invalid_manifest_and_keeps_serde_contract() {
    let fixture = Fixture::new();
    fixture.original(0, ORIGINAL);
    let mut manifest =
        load_repository_manifest(&fixture.roots(), Dataset::Clever, &ids(&["clever_0"])).unwrap();
    let serialized = serde_json::to_string(&manifest).unwrap();
    let validated = ValidatedPublicManifest::try_from(
        serde_json::from_str::<PublicManifest>(&serialized).unwrap(),
    )
    .unwrap();
    assert_eq!(
        validated
            .select(Dataset::Clever, &ids(&["clever_0"]))
            .unwrap(),
        manifest.tasks
    );
    assert_eq!(validated.as_manifest().schema, PUBLIC_MANIFEST_SCHEMA);
    assert_eq!(validated.into_manifest().tasks.len(), 1);
    manifest.tasks[0].signature.clear();
    assert!(ValidatedPublicManifest::try_from(manifest).is_err());
}

/// Offline, explicitly small source checks. No Lean, Python, tests or trajectories
/// are opened; absent repository assets are a reported skip for packaged builds.
#[test]
fn real_repository_public_assets_small_offline_sample() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let roots = RepositoryRoots::new(
        repo.join("clever/src/lean4/human_eval"),
        repo.join("clever-improving/CleverDataset/ImprovedMickey"),
        repo.join("verina/datasets/verina"),
    );
    if !roots.clever_original.is_dir() || !roots.clever_improved.is_dir() {
        eprintln!("SKIP: repository source assets not installed");
        return;
    }
    for dataset in [Dataset::Clever, Dataset::CleverImproved] {
        let manifest = load_repository_manifest(
            &roots,
            dataset,
            &ids(&["clever_0", "clever_8", "clever_125", "clever_129"]),
        )
        .unwrap();
        assert!(
            manifest.tasks[0]
                .natural_language
                .contains("has_close_elements")
        );
        assert!(manifest.tasks[1].signature.contains("Int × Int"));
        assert!(manifest.tasks[2].natural_language.contains("split_words"));
        assert!(
            manifest.tasks[2]
                .signature
                .contains("Option (List String) × Option Nat")
        );
        assert!(manifest.tasks[3].natural_language.contains("minPath"));
        assert!(manifest.tasks[3].signature.contains("List (List Nat)"));
        let serialized = serde_json::to_string(&manifest).unwrap();
        for marker in [
            "problem_spec",
            "proved.problem_",
            "spec_isomorphism",
            "correctness_proof",
            "test_cases",
        ] {
            assert!(!serialized.contains(marker));
        }
    }
}

#[test]
fn real_repository_public_asset_coverage_does_not_regress_audit_baseline() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let roots = RepositoryRoots::new(
        repo.join("clever/src/lean4/human_eval"),
        repo.join("clever-improving/CleverDataset/ImprovedMickey"),
        repo.join("verina/datasets/verina"),
    );
    if !roots.clever_original.is_dir() || !roots.clever_improved.is_dir() {
        eprintln!("SKIP: repository source assets not installed");
        return;
    }
    for dataset in [Dataset::Clever, Dataset::CleverImproved] {
        let mut count = 0;
        for number in 0..=163 {
            let source_number = match number {
                125 => 129,
                129 => 125,
                n => n,
            };
            let path = match dataset {
                Dataset::Clever => roots
                    .clever_original
                    .join(format!("problem_{source_number}.lean")),
                Dataset::CleverImproved => roots
                    .clever_improved
                    .join(format!("Problem{source_number}.lean")),
                _ => unreachable!(),
            };
            if !path.is_file() {
                continue;
            }
            match load_repository_manifest(&roots, dataset, &[format!("clever_{number}")]) {
                Ok(_) => count += 1,
                Err(e) => eprintln!("{dataset:?} {number}: {e:#}"),
            }
        }
        eprintln!("COVERAGE {dataset:?}: {count}");
        let baseline = if dataset == Dataset::Clever { 149 } else { 157 };
        assert!(
            count >= baseline,
            "asset coverage regressed: {count} < {baseline}"
        );
    }
}

#[test]
fn real_clever_public_signatures_have_task_type_descriptions() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let roots = RepositoryRoots::new(
        repo.join("clever/src/lean4/human_eval"),
        repo.join("clever-improving/CleverDataset/ImprovedMickey"),
        repo.join("verina/datasets/verina"),
    );
    if !roots.clever_original.is_dir() || !roots.clever_improved.is_dir() {
        eprintln!("SKIP: repository source assets not installed");
        return;
    }
    for dataset in [Dataset::Clever, Dataset::CleverImproved] {
        let mut accepted = 0;
        for number in 0..=163 {
            let id = format!("clever_{number}");
            let manifest = match load_repository_manifest(&roots, dataset, &[id.clone()]) {
                Ok(manifest) => manifest,
                Err(error) => {
                    eprintln!("TASK SOURCE REJECTED {dataset:?} {id}: {error:#}");
                    continue;
                }
            };
            let desc = manifest.tasks[0]
                .type_desc()
                .unwrap_or_else(|error| panic!("{dataset:?} {number}: {error:#}"));
            assert!(!desc.arguments.is_empty(), "{dataset:?} {number}");
            assert!(desc.result_value_type().is_ok(), "{dataset:?} {number}");
            accepted += 1;
        }
        eprintln!("TASK TYPES {dataset:?}: {accepted}");
        assert_eq!(accepted, 161);
    }
}

#[test]
fn improved_private_reference_helpers_are_isolated_from_public_manifest() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let assets = repo.join("clever-improving/CleverDataset/ImprovedMickey");
    if !assets.is_dir() {
        eprintln!("SKIP: repository source assets not installed");
        return;
    }
    let fixture = Fixture::new();
    let roots = fixture.roots();
    for (number, first_helper, second_helper) in [
        (119, "match_parens_balanced_aux", "match_parens_balanced"),
        (156, "miniRomanDigit", "intToMiniRomanSpec"),
    ] {
        let source = read(&assets.join(format!("Problem{number}.lean"))).unwrap();
        let id = format!("clever_{number}");
        let public = || {
            serde_json::to_vec(
                &load_repository_manifest(
                    &roots,
                    Dataset::CleverImproved,
                    std::slice::from_ref(&id),
                )
                .unwrap(),
            )
            .unwrap()
        };
        fixture.improved(number, &source);
        let public_before = public();
        let reference_before = load_improved_private_reference(&roots, &id).unwrap();
        let first = reference_before
            .find(&format!("def {first_helper} "))
            .unwrap();
        let second = reference_before
            .find(&format!("def {second_helper} "))
            .unwrap();
        assert!(first < second && second < reference_before.find("def problem_spec").unwrap());
        for marker in [
            "import ",
            "namespace ",
            "def implementation",
            "theorem correctness",
        ] {
            assert!(
                !reference_before.contains(marker),
                "private reference contains {marker}"
            );
        }
        for marker in [
            first_helper,
            second_helper,
            "precondition",
            "postcondition",
            "problem_spec",
            "correctness",
        ] {
            assert!(
                !std::str::from_utf8(&public_before)
                    .unwrap()
                    .contains(marker),
                "public manifest contains {marker}"
            );
        }

        // A change to a helper changes the exact private payload while leaving
        // the entire serialized public task and manifest byte-identical.
        let helper_line = format!("def {first_helper}");
        fixture.improved(
            number,
            &source.replace(
                &helper_line,
                &format!("-- changed private helper\n{helper_line}"),
            ),
        );
        assert_eq!(public(), public_before);
        assert_ne!(
            load_improved_private_reference(&roots, &id).unwrap(),
            reference_before
        );

        for bad in [
            source.replacen(&helper_line, "def unrelated", 1),
            source.replacen("namespace Spec", "def extra := 0\nnamespace Spec", 1),
            source.replacen("namespace Spec", "  abbrev extra := 0\nnamespace Spec", 1),
            source.replacen(
                "namespace Spec",
                "namespace Decoy\ndef extra := 0\nend Decoy\nnamespace Spec",
                1,
            ),
        ] {
            fixture.improved(number, &bad);
            assert!(load_improved_private_reference(&roots, &id).is_err());
        }
    }
}

#[test]
fn improved_other_private_references_keep_the_direct_spec_bytes() {
    let fixture = Fixture::new();
    fixture.improved(
        0,
        &IMPROVED.replace("namespace Spec", "def unrelated := 0\nnamespace Spec"),
    );
    assert_eq!(
        load_improved_private_reference(&fixture.roots(), "clever_0").unwrap(),
        "def problem_spec (impl : Int → Int) (x : Int) : Prop := PRIVATE_SPEC_SENTINEL\n"
    );
}

#[test]
fn improved_retains_only_exact_reviewed_public_palindrome_import() {
    let fixture = Fixture::new();
    fixture.improved(
        0,
        &IMPROVED.replace(
            "import CleverImports",
            "import CleverImports\nimport Mathlib.Data.List.Palindrome",
        ),
    );
    let manifest = load_repository_manifest(
        &fixture.roots(),
        Dataset::CleverImproved,
        &["clever_0".into()],
    )
    .unwrap();
    assert_eq!(
        manifest.tasks[0].support_definitions,
        [
            "import CleverImports",
            "import Mathlib.Data.List.Palindrome"
        ]
    );
    for forbidden in [
        "SecretOracle",
        "Mathlib.Data.List.Palindrome.Private",
        "CleverDataset.hidden_oracle",
    ] {
        fixture.improved(
            0,
            &IMPROVED.replace(
                "import CleverImports",
                &format!("import CleverImports\nimport {forbidden}"),
            ),
        );
        assert!(
            load_repository_manifest(
                &fixture.roots(),
                Dataset::CleverImproved,
                &["clever_0".into()]
            )
            .is_err()
        );
    }
}
