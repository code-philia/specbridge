import CleverImports

/-
Function: def total_match(lst1: List[str], lst2: List[str]) -> List[str]

Write a function that accepts two lists of strings and returns the list that has
total number of chars in the all strings of the list less than the other list.
If the two lists have the same number of chars, return the first list.

Public examples
total_match([], []) → []
total_match(["hi", "admin"], ["hI", "Hi"]) → ["hI", "Hi"]
total_match(["hi", "admin"], ["hi", "hi", "admin", "project"]) → ["hi", "admin"]
total_match(["hi", "admin"], ["hI", "hi", "hi"]) → ["hI", "hi", "hi"]
total_match(["4"], ["1", "2", "3", "4", "5"]) → ["4"]
-/

namespace P074

namespace Spec

-- Ground-truth specification

def precondition
    (lst1 : List String)
    (lst2 : List String) : Prop :=
  True

def postcondition
    (lst1 : List String)
    (lst2 : List String)
    (h_pre : precondition lst1 lst2)
    (implementation :
      (lst1 : List String) →
      (lst2 : List String) →
      (h_pre : precondition lst1 lst2) →
      List String)
    (result : List String) : Prop :=
  let sum_chars (xs : List String) : Int :=
    xs.foldl (fun acc a => acc + a.length) 0
  ((result = lst1) ∨ (result = lst2)) ∧
  (sum_chars result ≤ sum_chars lst1) ∧
  (sum_chars result ≤ sum_chars lst2) ∧
  ((sum_chars lst1 = sum_chars lst2) → result = lst1)

def problem_spec
    (implementation : List String → List String → List String)
    (lst1 : List String)
    (lst2 : List String) : Prop :=
  ∀ h_pre : precondition lst1 lst2,
    postcondition lst1 lst2 h_pre
      (fun lst1 lst2 _ => implementation lst1 lst2)
      (implementation lst1 lst2)

end Spec

namespace Impl

def implementation (lst1: List String) (lst2: List String) : List String :=
let sum_chars (xs: List String) : Int :=
  xs.foldl (λ acc a => acc + a.length) 0;
if sum_chars lst1 ≤ sum_chars lst2 then lst1 else lst2

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst1: List String) (lst2: List String)
: Spec.problem_spec Impl.implementation lst1 lst2
:= by
  intro _
  unfold Spec.postcondition implementation
  simp only
  split_ifs with h
  · -- sum_chars lst1 ≤ sum_chars lst2, result = lst1
    exact ⟨Or.inl rfl, le_refl _, h, fun _ => rfl⟩
  · -- sum_chars lst1 > sum_chars lst2, result = lst2
    push_neg at h
    exact ⟨Or.inr rfl, le_of_lt h, le_refl _, fun heq => absurd heq (ne_of_gt h)⟩

end Proof

end P074
