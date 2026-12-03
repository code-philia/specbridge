import CleverImports

/-
Function: def parse_nested_parens(paren_string: str) -> List[int]

Split the input at each literal space. The parentheses in each field must be balanced.
Return the maximum nesting depth of each field in input order, ignoring non-parenthesis
characters within a field. Keep empty fields, each with depth 0.
-/

namespace P006

namespace Spec

def precondition (paren_string : String) : Prop :=
  let groups := paren_string.split (fun c => c = ' ')
  ∀ group ∈ groups, balanced_paren_non_computable group '(' ')'

def postcondition
    (paren_string : String)
    (h_pre : precondition paren_string)
    (implementation :
      (paren_string : String) →
      (h_pre : precondition paren_string) →
      List Nat)
    (result : List Nat) : Prop :=
  let groups := paren_string.split (fun c => c = ' ')
  result.length = groups.length ∧
  ∀ i : Nat, i < result.length →
    count_max_paren_depth groups[i]! = result[i]!

def problem_spec
    (implementation : String → List Nat)
    (paren_string : String) : Prop :=
  ∀ h_pre : precondition paren_string,
    postcondition paren_string h_pre
      (fun paren_string _ => implementation paren_string)
      (implementation paren_string)

end Spec

namespace Impl

def implementation (paren_string : String) : List Nat :=
  (paren_string.split (fun c => c = ' ')).map count_max_paren_depth

end Impl

namespace Proof

theorem correctness (paren_string : String) :
    Spec.problem_spec Impl.implementation paren_string := by
  intro h_pre
  change ((_ : List Nat).length = _) ∧ _
  dsimp [Impl.implementation]
  constructor
  · simp
  · intro i hi
    simp only [List.length_map] at hi
    rw [getElem!_pos _ i hi, getElem!_pos _ i (by simpa using hi)]
    simp only [List.getElem_map]

end Proof

end P006
