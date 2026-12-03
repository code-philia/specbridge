import CleverImports

/-
Function: def sum_squares(lst: List[float]) -> int

You are given a list of numbers.
You need to return the sum of squared numbers in the given list,
round each element in the list to the upper int(Ceiling) first.
-/

namespace P133

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Rat) : Prop :=
  True

def postcondition
    (lst : List Rat)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Rat) →
      (h_pre : precondition lst) →
      Int)
    (result : Int) : Prop :=
  result = (lst.map (fun x => x.ceil ^ 2)).sum

def problem_spec
    (implementation : List Rat → Int)
    (lst : List Rat) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst : List Rat) : Int :=
  (lst.map (fun x => x.ceil ^ 2)).sum

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Rat)
: Spec.problem_spec Impl.implementation lst := by
  intro _
  rfl

end Proof

end P133
