import CleverImports

/-
Function: def incr_list(numbers: List[Int]) -> List[Int]

incr_list takes a list of integers as input and returns a new list
where each element is incremented by 1.

Public examples
incr_list([]) → []
incr_list([1, 3, -2, 1]) → [2, 4, -1, 2]
-/

namespace P042

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  -- spec
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      List Int)
    (result : List Int) : Prop :=
  -- spec
  (result.length = numbers.length) ∧
    ∀ i, i < numbers.length →
    result[i]! = numbers[i]! + 1

def problem_spec
    (implementation : List Int → List Int)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Int) : List Int :=
numbers.map (fun n => n + 1)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers : List Int)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  constructor
  · simp [Impl.implementation]
  · intro i hi
    have hm : i < (numbers.map (fun n => n + 1)).length := by
      simpa [Impl.implementation] using hi
    rw [Impl.implementation, getElem!_pos _ i hm, getElem!_pos numbers i hi,
      List.getElem_map]

end Proof

end P042
