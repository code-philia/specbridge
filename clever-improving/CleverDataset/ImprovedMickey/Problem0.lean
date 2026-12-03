import CleverImports
import CleverDataset.proved.problem_0

/-
Function: def has_close_elements(numbers: List[float], threshold: float) -> bool

Given a list of at least two numbers, return whether two distinct positions hold values whose
absolute difference is strictly less than the threshold. Equal values at different positions count
as a pair with difference zero.
-/

namespace P000

namespace Spec

def precondition (numbers : List Rat) (threshold : Rat) : Prop :=
  numbers.length > 1

def postcondition
    (numbers : List Rat)
    (threshold : Rat)
    (h_pre : precondition numbers threshold)
    (implementation :
      (numbers : List Rat) →
      (threshold : Rat) →
      (h_pre : precondition numbers threshold) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
    ∃ i : Fin numbers.length,
    ∃ j : Fin numbers.length,
      i ≠ j ∧
      |numbers.get i - numbers.get j| < threshold

def problem_spec
    (implementation : List Rat → Rat → Bool)
    (numbers : List Rat)
    (threshold : Rat) : Prop :=
  ∀ h_pre : precondition numbers threshold,
    postcondition numbers threshold h_pre
      (fun numbers threshold _ => implementation numbers threshold)
      (implementation numbers threshold)

end Spec

namespace Impl

def implementation (numbers : List Rat) (threshold : Rat) : Bool :=
  match numbers with
  | [] => false
  | x :: xs =>
      xs.any (fun y => |x - y| < threshold) || implementation xs threshold

end Impl

namespace Proof

theorem correctness
    (numbers : List Rat) (threshold : Rat) :
    Spec.problem_spec Impl.implementation numbers threshold := by
  have impl_eq (xs : List Rat) :
      Impl.implementation xs threshold = _root_.implementation xs threshold := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [Impl.implementation, _root_.implementation, ih]
  intro h_pre
  change Impl.implementation numbers threshold = true ↔ _
  rw [impl_eq]
  obtain ⟨result, hresult, hspec⟩ := _root_.correctness numbers threshold
  change _root_.implementation numbers threshold = result at hresult
  have hspec' := hspec h_pre
  simp only [List.get!_eq_getElem!] at hspec'
  change (if result then
    (∃ i j, i < numbers.length ∧ j < numbers.length ∧
      i ≠ j ∧ |numbers[i]! - numbers[j]!| < threshold)
    else ¬ (∃ i j, i < numbers.length ∧ j < numbers.length ∧
      i ≠ j ∧ |numbers[i]! - numbers[j]!| < threshold)) at hspec'
  have indices :
      (∃ i j, i < numbers.length ∧ j < numbers.length ∧
        i ≠ j ∧ |numbers[i]! - numbers[j]!| < threshold) ↔
      (∃ i j : Fin numbers.length, i ≠ j ∧
        |numbers.get i - numbers.get j| < threshold) := by
    constructor
    · rintro ⟨i, j, hi, hj, hij, hclose⟩
      refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_, ?_⟩
      · intro h
        exact hij (congrArg Fin.val h)
      · rw [getElem!_pos numbers i hi, getElem!_pos numbers j hj] at hclose
        exact hclose
    · rintro ⟨i, j, hij, hclose⟩
      refine ⟨i.val, j.val, i.isLt, j.isLt, ?_, ?_⟩
      · intro h
        exact hij (Fin.ext h)
      · rw [getElem!_pos numbers i.val i.isLt,
          getElem!_pos numbers j.val j.isLt]
        exact hclose
  rw [hresult, ← indices]
  cases result <;> simp_all

end Proof

end P000
