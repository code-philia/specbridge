import CleverImports

/-
Function: def odd_count(lst : list[str]) -> list[str]

Given a list of ASCII digit strings, produce one output string per input
string in the same order. In "the number of odd elements in the string i
of the input.", replace every lowercase i, including those inside words,
with the decimal count of odd digits in the corresponding string.
For example, ["1234567"] yields
["the number of odd elements 4n the str4ng 4 of the 4nput."].
-/

namespace P113

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List String) : Prop :=
  lst.all (fun s => s.data.all (fun c => c.isDigit))

def postcondition
    (lst : List String)
    (h_pre : precondition lst)
    (implementation :
      (lst : List String) →
      (h_pre : precondition lst) →
      List String)
    (result : List String) : Prop :=
  List.Forall₂
      (fun s output =>
        let numOddDigits :=
          (s.data.filter (fun c => c.isDigit ∧ c.toNat % 2 = 1)).length
        output =
          "the number of odd elements " ++ numOddDigits.repr ++
          "n the str" ++ numOddDigits.repr ++
          "ng " ++ numOddDigits.repr ++
          " of the " ++ numOddDigits.repr ++
          "nput.")
      lst
      result

def problem_spec
    (implementation : List String → List String)
    (lst : List String) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst: List String) : List String :=
  lst.map (fun s =>
    let num_odd_digits := (s.data.filter (fun c => c.isDigit ∧ c.toNat % 2 = 1)).length
    "the number of odd elements " ++ num_odd_digits.repr ++ "n the str" ++ num_odd_digits.repr ++ "ng " ++ num_odd_digits.repr ++ " of the " ++ num_odd_digits.repr ++ "nput.")

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List String)
: Spec.problem_spec Impl.implementation lst
:= by
  intro _
  unfold Spec.postcondition implementation
  clear ‹Spec.precondition lst›
  induction lst with
  | nil => exact List.Forall₂.nil
  | cons s ss ih => exact List.Forall₂.cons rfl ih

end Proof

end P113
