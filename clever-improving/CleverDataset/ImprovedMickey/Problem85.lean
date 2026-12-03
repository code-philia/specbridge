import CleverImports

/-
Function: def solve(n: list[int]) -> int

Given a non-empty list of integers lst, add the even elements that are at odd indices, counting the first element as index 0.
-/

namespace P085

def sumEvenOddIndices : List Int → Int
  | [] => 0
  | _ :: [] => 0
  | _ :: x :: xs => (if Even x then x else 0) + sumEvenOddIndices xs

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Int) : Prop :=
  lst ≠ []

def postcondition
    (lst : List Int)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Int) →
      (h_pre : precondition lst) →
      Int)
    (result : Int) : Prop :=
  result = sumEvenOddIndices lst

def problem_spec
    (implementation : List Int → Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst : List Int) : Int :=
  sumEvenOddIndices lst

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst
:= by
  intro _
  rfl

end Proof

end P085
