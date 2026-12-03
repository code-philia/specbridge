import CleverImports

/-
Function: def count_nums(arr: List[int]) -> int

Write a function count_nums which takes an array of integers and returns
the number of elements which has a sum of digits > 0.
If a number is negative, then its first signed digit will be negative:
e.g. -123 has signed digits -1, 2, and 3.
-/

namespace P108

def count_nums_digit_sum (x : Int) : Int :=
  let digs := Nat.digits 10 x.natAbs
  if x >= 0 then
    (List.map (fun t => (t : Int)) digs).sum
  else
    (List.map (fun t => (t : Int)) digs).sum - 2 * (digs.reverse[0]! : Int)

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  True

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      Int)
    (result : Int) : Prop :=
  result = ((arr.filter (fun x => decide (count_nums_digit_sum x > 0))).length : Int)

def problem_spec
    (implementation : List Int → Int)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

def implementation (arr : List Int) : Int :=
  (arr.filter (fun x => decide (count_nums_digit_sum x > 0))).length

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr
:= by
  intro _
  rfl

end Proof

end P108
