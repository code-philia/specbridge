import CleverImports

/-
Function: def sum_squares(lst: List[int]) -> int

This function will take a list of integers. For all entries in the list, the function shall square the integer entry if its index is a
multiple of 3 and will cube the integer entry if its index is a multiple of 4 and not a multiple of 3. The function will not
change the entries in the list whose indexes are not a multiple of 3 or 4. The function shall then return the sum of all entries.
Indices are zero-based, so the first entry is squared.
-/

namespace P142

def sum_squares_value : Nat → List Int → Int
  | _, [] => 0
  | index, value :: rest =>
      (if index % 3 = 0 then value ^ 2
       else if index % 4 = 0 then value ^ 3
       else value) +
      sum_squares_value (index + 1) rest

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Int) : Prop :=
  True

def postcondition
    (lst : List Int)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Int) →
      (h_pre : precondition lst) →
      Int)
    (result : Int) : Prop :=
  result = sum_squares_value 0 lst

def problem_spec
    (implementation : List Int → Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst : List Int) : Int := sum_squares_value 0 lst

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst : List Int)
: Spec.problem_spec Impl.implementation lst := by
  intro _
  rfl

end Proof

end P142
