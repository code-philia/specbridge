import CleverImports

/-
Function: def is_simple_power(x: int, n: int) -> bool

Given integers x and n, return True exactly when x = n^k for some nonnegative
integer exponent k. The exponent may be zero.

Public examples
is_simple_power(1, 4) → True
is_simple_power(2, 2) → True
is_simple_power(8, 2) → True
is_simple_power(3, 2) → False
is_simple_power(3, 1) → False
is_simple_power(5, 3) → False
-/

namespace P076

namespace Spec

-- Ground-truth specification

def precondition
    (x : Int)
    (n : Int) : Prop :=
  True

def postcondition
    (x : Int)
    (n : Int)
    (h_pre : precondition x n)
    (implementation :
      (x : Int) →
      (n : Int) →
      (h_pre : precondition x n) →
      Bool)
    (result : Bool) : Prop :=
  result ↔ ∃ k : Nat, x = n ^ k

def problem_spec
    (implementation : Int → Int → Bool)
    (x : Int)
    (n : Int) : Prop :=
  ∀ h_pre : precondition x n,
    postcondition x n h_pre
      (fun x n _ => implementation x n)
      (implementation x n)

end Spec

namespace Impl

def implementation (x: Int) (n: Int) : Bool :=
  (List.range (x.natAbs + 2)).any (fun k => x == n^k)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x: Int) (n: Int)
: Spec.problem_spec Impl.implementation x n
:= by
  intro _
  unfold Spec.postcondition implementation
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, rfl⟩
    by_cases hzero : n = 0
    · subst n
      cases k with
      | zero => exact ⟨0, by norm_num, rfl⟩
      | succ k => exact ⟨1, by simp, by simp⟩
    by_cases hone : n = 1
    · subst n
      exact ⟨0, by simp, by simp⟩
    by_cases hneg : n = -1
    · subst n
      refine ⟨k % 2, by omega, ?_⟩
      exact neg_one_pow_eq_pow_mod_two k
    have habs : 1 < n.natAbs := by
      rcases Int.natAbs_eq n with hn | hn <;> omega
    refine ⟨k, ?_, rfl⟩
    rw [Int.natAbs_pow]
    have := Nat.lt_pow_self (n := k) habs
    omega

end Proof

end P076
