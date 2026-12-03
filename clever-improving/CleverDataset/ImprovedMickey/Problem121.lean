import CleverImports

/-
Function: def solution(lst: List[int]) -> int

Given a non-empty list of integers, return the sum of all of the odd elements that
are at even indices, counting the first element as index 0.
-/

namespace P121

def sumOddElementsAtEvenPositions : List Int → Int
  | x :: _ :: xs =>
      (if x % 2 = 1 then x else 0) + sumOddElementsAtEvenPositions xs
  | [x] => if x % 2 = 1 then x else 0
  | [] => 0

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
  result = sumOddElementsAtEvenPositions lst

def problem_spec
    (implementation : List Int → Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst : List Int) : Int := sumOddElementsAtEvenPositions lst

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst := by
  intro _
  rfl

end Proof

end P121
