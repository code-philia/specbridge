import CleverImports

/-
Function: def is_multiply_prime(a: int) -> bool

Given an integer a less than 100, return True exactly when it is the product
of three prime numbers. The prime factors may repeat.

Public examples
is_multiply_prime(30) → True
-/

namespace P075

namespace Spec

-- Ground-truth specification

def precondition
    (a : Int) : Prop :=
  a < 100

def postcondition
    (a : Int)
    (h_pre : precondition a)
    (implementation :
      (a : Int) →
      (h_pre : precondition a) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      ∃ a' b c : Nat,
        Nat.Prime a' ∧
        Nat.Prime b ∧
        Nat.Prime c ∧
        a = Int.ofNat (a' * b * c)

def problem_spec
    (implementation : Int → Bool)
    (a : Int) : Prop :=
  ∀ h_pre : precondition a,
    postcondition a h_pre
      (fun a _ => implementation a)
      (implementation a)

end Spec

namespace Impl

def implementation (a : Int) : Bool :=
  (List.range 100).any fun p =>
    (List.range 100).any fun q =>
      (List.range 100).any fun r =>
        decide (Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
          a = Int.ofNat (p * q * r))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a: Int)
: Spec.problem_spec Impl.implementation a
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, q, _, r, _, hp, hq, hr, h⟩
    exact ⟨p, q, r, hp, hq, hr, h⟩
  · rintro ⟨p, q, r, hp, hq, hr, h⟩
    have hprod : p * q * r < 100 := by
      unfold Spec.precondition at h_pre
      rw [h] at h_pre
      exact Int.ofNat_lt.mp h_pre
    have hpq : p ≤ p * q := Nat.le_mul_of_pos_right _ hq.pos
    have hqp : q ≤ p * q := Nat.le_mul_of_pos_left _ hp.pos
    have hpqr : p * q ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
    have hrpq : r ≤ p * q * r := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hq.pos)
    exact ⟨p, by omega, q, by omega, r, by omega, hp, hq, hr, h⟩

end Proof

end P075
