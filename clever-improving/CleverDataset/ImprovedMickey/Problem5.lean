import CleverImports

/-
Function: def intersperse(numbers: List[int], delimiter: int) -> List[int]

Insert a number 'delimiter' between every two consecutive elements of input list `numbers`.

Public examples
intersperse([], 4) → []
intersperse([1, 2, 3], 4) → [1, 4, 2, 4, 3]
-/

namespace P005

namespace Spec

def precondition (numbers : List Int) (delimiter : Int) : Prop := True

def postcondition
    (numbers : List Int)
    (delimiter : Int)
    (h_pre : precondition numbers delimiter)
    (implementation :
      (numbers : List Int) →
      (delimiter : Int) →
      (h_pre : precondition numbers delimiter) →
      List Int)
    (result : List Int) : Prop :=
  result.length = 2 * numbers.length - 1 ∧
  (∀ i : Nat, i < numbers.length → result[2 * i]! = numbers[i]!) ∧
  (∀ i : Nat, i + 1 < numbers.length → result[2 * i + 1]! = delimiter)

def problem_spec
    (implementation : List Int → Int → List Int)
    (numbers : List Int)
    (delimiter : Int) : Prop :=
  ∀ h_pre : precondition numbers delimiter,
    postcondition numbers delimiter h_pre
      (fun numbers delimiter _ => implementation numbers delimiter)
      (implementation numbers delimiter)

end Spec

namespace Impl

def implementation (numbers : List Int) (delimiter : Int) : List Int :=
  numbers.intersperse delimiter

end Impl

namespace Proof

theorem correctness (numbers : List Int) (delimiter : Int) :
    Spec.problem_spec Impl.implementation numbers delimiter := by
  intro h_pre
  change (numbers.intersperse delimiter).length = _ ∧ _
  refine ⟨List.length_intersperse, ?_, ?_⟩
  · intro i hi
    simp only [Impl.implementation, getElem!_def, List.getElem?_intersperse_two_mul]
  · intro i hi
    simp only [Impl.implementation, getElem!_def,
      List.getElem?_intersperse_two_mul_add_one hi]

end Proof

end P005
