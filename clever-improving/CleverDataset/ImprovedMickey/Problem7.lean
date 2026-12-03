import CleverImports

/-
Function: def filter_by_substring(strings: List[str], substring: str) -> List[str]

Keep every string that contains the given substring, in input order and with
duplicates preserved.

Public examples
filter_by_substring([], "a") → []
filter_by_substring(["abc", "bacd", "cde", "array"], "a") → ["abc", "bacd", "array"]
-/

namespace P007

namespace Spec

def precondition (strings : List String) (substring : String) : Prop := True

def postcondition
    (strings : List String)
    (substring : String)
    (h_pre : precondition strings substring)
    (implementation :
      (strings : List String) →
      (substring : String) →
      (h_pre : precondition strings substring) →
      List String)
    (result : List String) : Prop :=
  result = strings.filter (fun s => s.containsSubstr substring)

def problem_spec
    (implementation : List String → String → List String)
    (strings : List String)
    (substring : String) : Prop :=
  ∀ h_pre : precondition strings substring,
    postcondition strings substring h_pre
      (fun strings substring _ => implementation strings substring)
      (implementation strings substring)

end Spec

namespace Impl

def implementation (strings : List String) (substring : String) : List String :=
  strings.filter (fun s => s.containsSubstr substring)

end Impl

namespace Proof

theorem correctness (strings : List String) (substring : String) :
    Spec.problem_spec Impl.implementation strings substring := by
  intro h_pre
  rfl

end Proof

end P007
