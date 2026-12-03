import CleverImports

/-
Function: def move_one_ball(arr: List[int]) -> bool

We have an array 'arr' of N integers arr[1], arr[2], ..., arr[N].The
numbers in the array will be randomly ordered. Your task is to determine if
it is possible to get an array sorted in non-decreasing order by performing
the following operation on the given array:
    You are allowed to perform right shift operation any number of times.

One right shift moves the last element to the front and shifts every
other element one position to the right. Return true if some number of
shifts, including zero, gives non-decreasing order and false otherwise.
An empty list returns true. The list is guaranteed to have distinct elements.
-/

namespace P109

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  arr.Nodup

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      arr = [] ∨
        ∃ i : Nat,
          i < arr.length ∧
            List.Sorted Int.le (arr.drop i ++ arr.take i)

def problem_spec
    (implementation : List Int → Bool)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (arr : List Int) : Bool :=
  arr.isEmpty || (List.range arr.length).any
    (fun i => decide (List.Pairwise (· ≤ ·) (arr.drop i ++ arr.take i)))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr
:= by
  intro _
  simp [Spec.postcondition, implementation, List.any_eq_true, List.Sorted, Int.le, Int.le_def]
  rfl

end Proof

end P109
