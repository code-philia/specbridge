import CleverImports

/-
Function: def sum_to_n(n: Nat) -> Nat

Given a nonnegative integer n, sum the integers from 1 through n inclusive.
The result for n = 0 is 0.

Public examples
sum_to_n(30) → 465
sum_to_n(100) → 4950
-/

namespace P060

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- input condition
  True
  -- spec

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- input condition
  2 * result = n * (n + 1)

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation : Nat → Nat
  | 0 => 0
  | n + 1 => implementation n + (n + 1)

end Impl

namespace Proof

private lemma implementation_closed_form (n : Nat) :
    2 * Impl.implementation n = n * (n + 1) := by
  induction n with
  | zero =>
      simp [Impl.implementation]
  | succ n ih =>
      simp [Impl.implementation]
      calc
        2 * (Impl.implementation n + (n + 1)) =
            2 * Impl.implementation n + 2 * (n + 1) := by ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
        _ = (n + 1) * (n + 1 + 1) := by ring

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  exact implementation_closed_form n

end Proof

end P060
