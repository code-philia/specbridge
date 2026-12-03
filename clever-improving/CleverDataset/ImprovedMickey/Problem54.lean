import CleverImports

/-
Function: def same_chars(s0: string, s1: string) -> Bool

Return True exactly when the two strings contain the same set of characters.
Compare characters as written and ignore their order and frequencies.

Public examples
same_chars("eabcdzzzz", "dddzzzzzzzddeddabc") → True
same_chars("eabcd", "dddddddabc") → False
-/

namespace P054

namespace Spec

-- Ground-truth specification

def precondition
    (s0 s1 : String) : Prop :=
  -- spec
  True

def postcondition
    (s0 s1 : String)
    (h_pre : precondition s0 s1)
    (implementation :
      (s0 s1 : String) →
      (h_pre : precondition s0 s1) →
      Bool)
    (result : Bool) : Prop :=
  -- spec
  result ↔ (∀ c : Char, c ∈ s0.toList ↔ c ∈ s1.toList)

def problem_spec
    (implementation : String → String → Bool)
    (s0 s1 : String) : Prop :=
  ∀ h_pre : precondition s0 s1,
    postcondition s0 s1 h_pre
      (fun s0 s1 _ => implementation s0 s1)
      (implementation s0 s1)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s0 s1: String) : Bool :=
decide (∀ c : Char, c ∈ s0.toList ↔ c ∈ s1.toList)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s0 s1: String)
: Spec.problem_spec Impl.implementation s0 s1  :=
by
  intro h_pre
  simp [Spec.postcondition, Impl.implementation]

end Proof

end P054
