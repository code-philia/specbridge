import CleverImports

/-
Function: def eat(number: Nat, need: Nat, remaining: Nat) -> List Nat

You're a hungry rabbit, and you already have eaten a certain number of carrots,
but now you need to eat more carrots to complete the day's meals.
you should return an array of [ total number of eaten carrots after your meals,
                                the number of carrots left after your meals ]
If there are not enough remaining carrots, eat all the remaining carrots.
Otherwise eat exactly the number needed.

`number` is the count already eaten, `need` is the count still needed,
and `remaining` is the count in stock. Each is an integer from 0 to 1000
inclusive.
-/

namespace P159

namespace Spec

-- Ground-truth specification

def precondition
    (number : Nat)
    (need : Nat)
    (remaining : Nat) : Prop :=
  number ≤ 1000 ∧ need ≤ 1000 ∧ remaining ≤ 1000

def postcondition
    (number : Nat)
    (need : Nat)
    (remaining : Nat)
    (h_pre : precondition number need remaining)
    (implementation :
      (number : Nat) →
      (need : Nat) →
      (remaining : Nat) →
      (h_pre : precondition number need remaining) →
      List Nat)
    (result : List Nat) : Prop :=
  result.length = 2 ∧
    (need ≤ remaining →
      result[0]! - need = number ∧
      need = remaining - result[1]!) ∧
    (remaining < need →
      result[0]! - remaining = number ∧
      result[1]! = 0)

def problem_spec
    (implementation : Nat → Nat → Nat → List Nat)
    (number : Nat)
    (need : Nat)
    (remaining : Nat) : Prop :=
  ∀ h_pre : precondition number need remaining,
    postcondition number need remaining h_pre
      (fun number need remaining _ => implementation number need remaining)
      (implementation number need remaining)

end Spec

namespace Impl

def implementation (a b c: Nat) : List Nat :=
[a + Nat.min b c, c - b]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b c: Nat)
: Spec.problem_spec Impl.implementation a b c := by
  intro _
  unfold Spec.postcondition implementation
  by_cases h : b ≤ c <;> simp [Nat.min_def, h] <;> omega

end Proof

end P159
