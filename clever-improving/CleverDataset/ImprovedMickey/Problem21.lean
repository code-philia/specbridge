import CleverImports

/-
Function: def rescale_to_unit(numbers: List[float]) -> List[float]

Given at least two numbers that are not all equal, rescale them linearly so that
the minimum becomes 0 and the maximum becomes 1. Preserve input order and replace
each x with (x - minimum) / (maximum - minimum).

Public examples
rescale_to_unit([1.0, 2.0, 3.0, 4.0, 5.0]) → [0.0, 0.25, 0.5, 0.75, 1.0]
-/

namespace P021

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Rat) : Prop :=
  2 ≤ numbers.length ∧
    numbers.min?.isSome ∧
    numbers.max?.isSome ∧
    numbers.min?.get! ≠ numbers.max?.get!

def postcondition
    (numbers : List Rat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Rat) →
      (h_pre : precondition numbers) →
      List Rat)
    (result : List Rat) : Prop :=
  let min_elem := numbers.min?.get!
    let max_elem := numbers.max?.get!
    let range := max_elem - min_elem
    result.length = numbers.length∧
    (∀ i, i < numbers.length →
      result[i]! = (numbers[i]! - min_elem) / range) ∧
    (∀ i, i < result.length → 0 ≤ result[i]! ∧ result[i]! ≤ 1) ∧
    (∃ i, i < result.length ∧ result[i]! = 0) ∧
    (∃ i, i < result.length ∧ result[i]! = 1)

def problem_spec
    (implementation : List Rat → List Rat)
    (numbers : List Rat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Rat): List Rat :=
  let lo := numbers.min?.get!
  let hi := numbers.max?.get!
  numbers.map (fun x => (x - lo) / (hi - lo))

end Impl

namespace Proof

private instance : Std.MaxEqOr Rat :=
  ⟨fun a b => by
    rcases le_total a b with hab | hba
    · exact Or.inr (max_eq_right hab)
    · exact Or.inl (max_eq_left hba)⟩

private instance : Std.LawfulOrderSup Rat :=
  ⟨fun a b c => by
    simp [Rat.instMax, maxOfLe]⟩

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Rat)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  obtain ⟨hlen, hminSome, hmaxSome, hne⟩ := h_pre
  obtain ⟨lo, hmin⟩ := (Option.isSome_iff_exists.mp hminSome)
  obtain ⟨hi, hmax⟩ := (Option.isSome_iff_exists.mp hmaxSome)
  have hloMem : lo ∈ numbers := List.min?_mem hmin
  have hhiMem : hi ∈ numbers := List.max?_mem hmax
  have hlo : ∀ x ∈ numbers, lo ≤ x := (List.le_min?_iff hmin).mp le_rfl
  have hhi : ∀ x ∈ numbers, x ≤ hi := (List.max?_le_iff hmax).mp le_rfl
  have hne' : lo ≠ hi := by simpa [hmin, hmax] using hne
  have hpos : 0 < hi - lo := by
    have hle := hlo hi hhiMem
    have hlt : lo < hi := lt_of_le_of_ne hle hne'
    exact sub_pos.mpr hlt
  dsimp [Spec.postcondition, Impl.implementation]
  simp only [hmin, hmax, Option.get!_some, List.length_map]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro i hiIdx
    rw [getElem!_pos _ i (by simpa using hiIdx), getElem!_pos _ i hiIdx]
    simp only [List.getElem_map]
  · intro i hiIdx
    rw [getElem!_pos _ i (by simpa using hiIdx), List.getElem_map]
    have hm := List.getElem_mem hiIdx
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hlo _ hm)) hpos.le
    · apply (div_le_one hpos).mpr
      linarith [hhi _ hm]
  · obtain ⟨i, hiIdx, heq⟩ := List.mem_iff_getElem.mp hloMem
    refine ⟨i, hiIdx, ?_⟩
    rw [getElem!_pos _ i (by simpa using hiIdx), List.getElem_map, heq]
    simp
  · obtain ⟨i, hiIdx, heq⟩ := List.mem_iff_getElem.mp hhiMem
    refine ⟨i, hiIdx, ?_⟩
    rw [getElem!_pos _ i (by simpa using hiIdx), List.getElem_map, heq]
    exact div_self (ne_of_gt hpos)

end Proof

end P021
