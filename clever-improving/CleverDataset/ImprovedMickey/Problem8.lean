import CleverImports

/-
Function: def sum_product(numbers: List[int]) -> Tuple[int, int]

Return the sum and product of all integers in the list.
The empty sum is 0 and the empty product is 1.

Public examples
sum_product([]) → (0, 1)
sum_product([1, 2, 3, 4]) → (10, 24)
-/

namespace P008

namespace Spec

def precondition (numbers : List Int) : Prop := True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      Int × Int)
    (result : Int × Int) : Prop :=
  result = (numbers.sum, numbers.prod)

def problem_spec
    (implementation : List Int → Int × Int)
    (numbers : List Int) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementation (numbers : List Int) : Int × Int :=
  (numbers.sum, numbers.prod)

end Impl

namespace Proof

theorem correctness (numbers : List Int) :
    Spec.problem_spec Impl.implementation numbers := by
  intro h_pre
  rfl

end Proof

end P008
