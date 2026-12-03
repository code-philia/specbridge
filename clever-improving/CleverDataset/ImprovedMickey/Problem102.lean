import CleverImports

/-
Function: def choose_num(x: int, y: int) -> int

This function takes two positive integers x and y and returns the
biggest even integer number that is in the range [x, y] inclusive. If
there's no such number, then the function should return -1.
-/

namespace P102

namespace Spec

-- Ground-truth specification

def precondition
    (x : Int)
    (y : Int) : Prop :=
  0 < x ∧ 0 < y

def postcondition
    (x : Int)
    (y : Int)
    (h_pre : precondition x y)
    (implementation :
      (x : Int) →
      (y : Int) →
      (h_pre : precondition x y) →
      Int)
    (result : Int) : Prop :=
  (result = -1 ∨ (x ≤ result ∧ result ≤ y ∧ Even result)) ∧
    (result = -1 ∨ (∀ i : Int, (x ≤ i ∧ i ≤ y ∧ Even i) → result ≥ i)) ∧
    (result = -1 ↔ (x > y ∨ (x = y ∧ Odd x ∧ Odd y)))

def problem_spec
    (implementation : Int → Int → Int)
    (x : Int)
    (y : Int) : Prop :=
  ∀ h_pre : precondition x y,
    postcondition x y h_pre
      (fun x y _ => implementation x y)
      (implementation x y)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (x: Int) (y: Int) : Int :=
if y < x then
  -1
else if Even y then
  y
else if y - 1 < x then
  -1
else
  y - 1

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x: Int) (y: Int)
: Spec.problem_spec Impl.implementation x y
:= by
  intro h_pre
  rcases h_pre with ⟨hx, hy⟩
  unfold Spec.postcondition implementation
  split_ifs with h1 h2 h3
  · simp only [true_or, true_iff, true_and]
    exact Or.inl h1
  · have hn : y ≠ -1 := by omega
    have hnot : ¬(x > y ∨ (x = y ∧ Odd x ∧ Odd y)) := by
      rintro (h | ⟨_, _, ho⟩)
      · omega
      · exact (Int.not_even_iff_odd.mpr ho) h2
    simp only [hn, false_or, false_iff]
    exact ⟨⟨by omega, le_rfl, h2⟩, fun i hi => hi.2.1, hnot⟩
  · have heq : x = y := by omega
    have ho := Int.not_even_iff_odd.mp h2
    simp only [true_or, true_iff, true_and]
    exact Or.inr ⟨heq, heq.symm ▸ ho, ho⟩
  · have he : Even (y - 1) := by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp h2
      exact ⟨k, by omega⟩
    have hn : y - 1 ≠ -1 := by omega
    simp only [hn, false_or, false_iff]
    refine ⟨⟨by omega, by omega, he⟩, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ y := fun eq => h2 (eq ▸ hi.2.2)
      omega
    · rintro (h | ⟨h, _, _⟩) <;> omega

end Proof

end P102
