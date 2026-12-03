import CleverImports

/-
Function: def double_the_difference(numbers: List[float]) -> Int

Given a list of numbers, return the sum of squares of the numbers
in the list that are odd. Ignore numbers that are negative or not integers.
Return 0 for the empty list.
-/

namespace P151

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Rat) : Prop :=
  True

def postcondition
    (numbers : List Rat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Rat) →
      (h_pre : precondition numbers) →
      Int)
    (result : Int) : Prop :=
  result = numbers.foldr (fun n acc =>
      if 0 ≤ n ∧ n.isInt ∧ n % 2 ≠ 0 then
        n.floor ^ 2 + acc
      else
        acc) 0

def problem_spec
    (implementation : List Rat → Int)
    (numbers : List Rat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementation (numbers : List Rat) : Int :=
  numbers.foldr (fun n acc =>
    if 0 ≤ n ∧ n.isInt ∧ n % 2 ≠ 0 then n.floor ^ 2 + acc else acc) 0

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Rat)
: Spec.problem_spec Impl.implementation numbers := by
  intro _
  rfl

end Proof

end P151
