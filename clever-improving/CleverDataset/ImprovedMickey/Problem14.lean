import CleverImports

/-
Function: def all_prefixes(string: str) -> List[str]

Return all nonempty prefixes of the input string, from shortest to longest, including the
whole string if nonempty. An empty input gives an empty list.
-/

namespace P014

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      List String)
    (result : List String) : Prop :=
  result.length = string.length ∧
    ∀ (i : Nat) (hi : i < result.length),
      result.get ⟨i, hi⟩ = string.take (i + 1)

def problem_spec
    (implementation : String → List String)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String) : List String :=
  (List.range string.length).map (fun i => string.take (i + 1))

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string
:=
by
  intro h_pre
  dsimp [Spec.postcondition, Impl.implementation]
  refine ⟨?_, ?_⟩
  · simp
  · intro i hi
    have hi' : i < string.length := by simpa using hi
    simp [List.getElem_map, List.getElem_range, hi']

end Proof

end P014
