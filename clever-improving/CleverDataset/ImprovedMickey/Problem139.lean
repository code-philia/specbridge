import CleverImports

/-
Function: def special_factorial(n: int) -> int

The Brazilian factorial is defined as:
brazilian_factorial(n) = n! * (n-1)! * (n-2)! * ... * 1!
where n > 0. Please write a function that computes the Brazilian factorial.
-/

namespace P139

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  0 < n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  result = Finset.prod (Finset.range (n + 1)) Nat.factorial

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n: Nat) : Nat :=
  match n with
  | 0 => 1
  | k + 1 => Nat.factorial (k + 1) * implementation k

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n := by
  intro _
  unfold Spec.postcondition
  clear ‹Spec.precondition n›
  induction n with
  | zero => simp [implementation]
  | succ n ih => simp [implementation, Finset.prod_range_succ, ih, Nat.mul_comm]

end Proof

end P139
