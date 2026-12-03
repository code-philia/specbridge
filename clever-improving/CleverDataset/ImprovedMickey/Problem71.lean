import CleverImports

/-
Function: def triangle_area(a: float, b: float, c: float) -> float

Given three side lengths, return -1 if any two sides sum to at most the third.
For a valid triangle, approximate its area. The original task asks for rounding
to two decimal places. In this version the rational result must have a square
within 0.0001 of the squared area. With s = (a + b + c) / 2, the squared area
is s * (s - a) * (s - b) * (s - c).

Public examples (The valid-triangle example shows one acceptable result)
triangle_area(3, 4, 5) → 6
triangle_area(1, 2, 10) → -1
-/

namespace P071

namespace Spec

-- Ground-truth specification

def precondition
    (a : Rat)
    (b : Rat)
    (c : Rat) : Prop :=
  True

def postcondition
    (a : Rat)
    (b : Rat)
    (c : Rat)
    (h_pre : precondition a b c)
    (implementation :
      (a : Rat) →
      (b : Rat) →
      (c : Rat) →
      (h_pre : precondition a b c) →
      Rat)
    (result : Rat) : Prop :=
  let is_valid_triangle :=
      (a + b > c) ∧ (a + c > b) ∧ (b + c > a)
    let s := (a + b + c) / 2
    if is_valid_triangle then
      |result ^ 2 - (s * (s - a) * (s - b) * (s - c))| ≤ ((1 : Rat) / 10000)
    else
      result = -1

def problem_spec
    (implementation : Rat → Rat → Rat → Rat)
    (a : Rat)
    (b : Rat)
    (c : Rat) : Prop :=
  ∀ h_pre : precondition a b c,
    postcondition a b c h_pre
      (fun a b c _ => implementation a b c)
      (implementation a b c)

end Spec

namespace Impl

private lemma approximate_sqrt_exists (a : Rat) (ha : 0 ≤ a) :
    ∃ q : Rat, 0 ≤ q ∧ |q ^ 2 - a| ≤ (1 : Rat) / 10000 := by
  have haR : (0 : Real) ≤ a := by exact_mod_cast ha
  have hbR : (0 : Real) ≤ (a : Real) + 1 / 10000 := by linarith
  have hlt : Real.sqrt (a : Real) < Real.sqrt ((a : Real) + 1 / 10000) :=
    Real.sqrt_lt_sqrt haR (by linarith)
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn hlt
  have hs := Real.sq_sqrt haR
  have ht := Real.sq_sqrt hbR
  have hs0 := Real.sqrt_nonneg (a : Real)
  have ht0 := Real.sqrt_nonneg ((a : Real) + 1 / 10000)
  have hq0 : (0 : Real) ≤ q := by linarith
  have hlow : (a : Real) ≤ (q : Real) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlo)
      (show 0 < (q : Real) + Real.sqrt (a : Real) by linarith)]
  have hhigh : (q : Real) ^ 2 < (a : Real) + 1 / 10000 := by
    nlinarith [mul_pos (sub_pos.mpr hhi)
      (show 0 < Real.sqrt ((a : Real) + 1 / 10000) + (q : Real) by linarith)]
  refine ⟨q, by exact_mod_cast hq0, ?_⟩
  have hbound : |(q : Real) ^ 2 - (a : Real)| ≤ (1 : Real) / 10000 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  apply (Rat.cast_le (K := Real)).mp
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using hbound

private lemma heron_nonneg (a b c : Rat)
    (h : a + b > c ∧ a + c > b ∧ b + c > a) :
    0 ≤ ((a + b + c) / 2) * ((a + b + c) / 2 - a) *
      ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c) := by
  obtain ⟨hab, hac, hbc⟩ := h
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (by linarith)) (by linarith)

def implementation (a b c : Rat) : Rat :=
  if h : a + b > c ∧ a + c > b ∧ b + c > a then
    Encodable.choose (approximate_sqrt_exists
      (((a + b + c) / 2) * ((a + b + c) / 2 - a) *
        ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c))
      (heron_nonneg a b c h))
  else -1

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a: Rat) (b: Rat) (c: Rat)
: Spec.problem_spec Impl.implementation a b c
:= by
  intro _
  unfold Spec.postcondition implementation
  dsimp only
  split_ifs with h
  · exact (Encodable.choose_spec (approximate_sqrt_exists _ (heron_nonneg a b c h))).2
  · rfl

end Proof

end P071
