import CleverImports

/-
Function: def cycpattern_check(String a, String b) -> Bool

You are given 2 words. You need to return True if the second word or any of its rotations is a substring in the first word, else False. The empty second word is a
substring of every first word.
-/

namespace P154

namespace Spec

-- Ground-truth specification

def precondition
    (a : String)
    (b : String) : Prop :=
  True

def postcondition
    (a : String)
    (b : String)
    (h_pre : precondition a b)
    (implementation :
      (a : String) →
      (b : String) →
      (h_pre : precondition a b) →
      Bool)
    (result : Bool) : Prop :=
  (b.length = 0 → result = true) ∧
    (0 < b.length →
      (result = true ↔
        b.length ≤ a.length ∧
        ∃ i : Nat, i < b.length ∧
          let b_rotation := b.drop i ++ b.take i
          a.containsSubstr b_rotation))

def problem_spec
    (implementation : String → String → Bool)
    (a : String)
    (b : String) : Prop :=
  ∀ h_pre : precondition a b,
    postcondition a b h_pre
      (fun a b _ => implementation a b)
      (implementation a b)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (a b : String) : Bool :=
  if b.length = 0 then true else
    decide (b.length ≤ a.length) &&
      (List.range b.length).any (fun i => a.containsSubstr (b.drop i ++ b.take i))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b: String)
: Spec.problem_spec Impl.implementation a b := by
  intro _
  unfold Spec.postcondition implementation
  by_cases h : b.length = 0
  · simp [h]
  · simp [h, List.any_eq_true]

end Proof

end P154
