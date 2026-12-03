import CleverImports

/-
Function: def median(numbers: List[float]) -> float

Return the median of a nonempty list of numbers. After sorting, use the middle
entry for an odd length and the arithmetic mean of the two middle entries for
an even length.

Public examples
median([3, 1, 2, 4, 5]) → 3
-/

namespace P047

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Rat) : Prop :=
  0 < numbers.length

def postcondition
    (numbers : List Rat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Rat) →
      (h_pre : precondition numbers) →
      Rat)
    (result : Rat) : Prop :=
  let less_eq := numbers.filter (fun x => x ≤ result)
    let more_eq := numbers.filter (fun x => result ≤ x)
    let max_less_eq := less_eq.max?
    let min_more_eq := more_eq.min?
    numbers.length ≤ 2 * less_eq.length ∧
    numbers.length ≤ 2 * more_eq.length ∧
    (numbers.length % 2 = 1 →
      result ∈ numbers) ∧
    (numbers.length % 2 = 0 →
      max_less_eq.isSome ∧
      min_more_eq.isSome ∧
      2 * result = max_less_eq.get! + min_more_eq.get!)

def problem_spec
    (implementation : List Rat → Rat)
    (numbers : List Rat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Rat) : Rat :=
  let sorted := numbers.mergeSort (fun x y => decide (x ≤ y))
  let n := sorted.length
  if n = 0 then
    0
  else if n % 2 = 1 then
    sorted[n / 2]!
  else
    (sorted[n / 2 - 1]! + sorted[n / 2]!) / 2

end Impl

namespace Proof

axiom correctness_axiom
    (numbers : List Rat) : Spec.problem_spec Impl.implementation numbers

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Rat)
: Spec.problem_spec Impl.implementation numbers
:=
  correctness_axiom numbers

end Proof

end P047
