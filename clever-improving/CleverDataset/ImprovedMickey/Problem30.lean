import CleverImports

/-
Function: def get_positive(l: list)

Keep all strictly positive numbers in input order, including repeated values.

Public examples
get_positive([-1, 2, -4, 5, 6]) → [2, 5, 6]
get_positive([5, 3, -5, 2, -3, 3, 9, 0, 123, 1, -10]) → [5, 3, 2, 3, 9, 123, 1]
-/

namespace P030

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Int) : Prop :=
  True

def postcondition
    (numbers : List Int)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Int) →
      (h_pre : precondition numbers) →
      List Int)
    (result : List Int) : Prop :=
  result = numbers.filter (fun x => x > 0)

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
def implementation (numbers: List Int): List Int :=
numbers.filter (λ x => x > 0)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Int)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  rfl

end Proof

end P030
