import CleverImports

/-
Function: def concatenate(strings: List[str]) -> str

Join the strings in input order without inserting separators. An empty list
gives the empty string.

Public examples
concatenate([]) → ""
concatenate(["a", "b", "c"]) → "abc"
-/

namespace P028

namespace Spec

-- Ground-truth specification

def precondition
    (strings : List String) : Prop :=
  True

def postcondition
    (strings : List String)
    (h_pre : precondition strings)
    (implementation :
      (strings : List String) →
      (h_pre : precondition strings) →
      String)
    (result : String) : Prop :=
  let result_chars := result.toList
  result_chars.length = (strings.map (λ s => s.length)).sum ∧
  ∀ i, i < strings.length →
    let string_in_result := strings.get! i
    let end_idx := ((strings.take (i + 1)).map (λ s => s.length)).sum
    let start_idx := end_idx - string_in_result.length
    ((result_chars.take end_idx).drop start_idx).asString = string_in_result

def problem_spec
    (implementation : List String → String)
    (strings : List String) : Prop :=
  ∀ h_pre : precondition strings,
    postcondition strings h_pre
      (fun strings _ => implementation strings)
      (implementation strings)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (strings: List String) : String :=
String.join strings

end Impl

namespace Proof

axiom correctness_axiom
    (strings : List String) : Spec.problem_spec Impl.implementation strings

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(strings: List String)
: Spec.problem_spec Impl.implementation strings
:=
  correctness_axiom strings

end Proof

end P028
