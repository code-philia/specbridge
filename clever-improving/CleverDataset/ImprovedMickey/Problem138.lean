import CleverImports

/-
Function: def is_equal_to_sum_even(n: int) -> Bool

Evaluate whether the given number n can be written as the sum of exactly 4 positive even numbers
-/

namespace P138

namespace Spec

-- Ground-truth specification

def precondition
    (n : Int) : Prop :=
  True

def postcondition
    (n : Int)
    (h_pre : precondition n)
    (implementation :
      (n : Int) →
      (h_pre : precondition n) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      ∃ a b c d : Int,
        0 < a ∧ Even a ∧
        0 < b ∧ Even b ∧
        0 < c ∧ Even c ∧
        0 < d ∧ Even d ∧
        a + b + c + d = n

def problem_spec
    (implementation : Int → Bool)
    (n : Int) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n: Int) : Bool :=
  if n ≥ 8 ∧ n % 2 = 0 then true else false

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Int)
: Spec.problem_spec Impl.implementation n := by
  intro h_pre
  unfold Spec.postcondition implementation
  by_cases hcond : n ≥ 8 ∧ n % 2 = 0
  · -- case: n ≥ 8 and n is even
    simp only [hcond, and_self, ↓reduceIte]
    constructor
    · intro _
      obtain ⟨hge, hmod⟩ := hcond
      -- n = 2 + 2 + 2 + (n - 6)
      refine ⟨2, n - 6, 2, 2, by norm_num, ⟨1, by ring⟩, ?_, ?_, by norm_num, ⟨1, by ring⟩, by norm_num, ⟨1, by ring⟩, by ring⟩
      · linarith
      · have heven : Even n := by rwa [Int.even_iff]
        exact Even.sub heven ⟨3, by ring⟩
    · intro _; trivial
  · -- case: not (n ≥ 8 and n is even)
    simp only [hcond, ↓reduceIte]
    constructor
    · intro h; exact absurd h (by simp)
    · intro ⟨a, b, c, d, ha_pos, ha_even, hb_pos, hb_even, hc_pos, hc_even, hd_pos, hd_even, hsum⟩
      exfalso
      push_neg at hcond
      obtain ⟨ha_val, ha_eq⟩ := ha_even
      obtain ⟨hb_val, hb_eq⟩ := hb_even
      obtain ⟨hc_val, hc_eq⟩ := hc_even
      obtain ⟨hd_val, hd_eq⟩ := hd_even
      subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq
      -- ha_val + ha_val > 0 means ha_val ≥ 1
      have ha1 : 1 ≤ ha_val := by linarith
      have hb1 : 1 ≤ hb_val := by linarith
      have hc1 : 1 ≤ hc_val := by linarith
      have hd1 : 1 ≤ hd_val := by linarith
      have hge8 : n ≥ 8 := by linarith
      have heven : n % 2 = 0 := by
        rw [← hsum]; ring_nf; omega
      exact absurd heven (hcond hge8)

end Proof

end P138
