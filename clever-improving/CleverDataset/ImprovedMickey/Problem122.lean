import CleverImports

/-
Function: def add_elements(arr: List[int], k: int) -> int

Given a non-empty array of integers arr and an integer k, return
the sum of the elements whose decimal representation is at most two
characters long, counting a leading minus sign, among the first k elements.
The array length is between 1 and 100 inclusive, and 1 <= k <= len(arr).
-/

namespace P122

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int)
    (k : Nat) : Prop :=
  1 ≤ arr.length ∧ arr.length ≤ 100 ∧ 1 ≤ k ∧ k ≤ arr.length

def postcondition
    (arr : List Int)
    (k : Nat)
    (h_pre : precondition arr k)
    (implementation :
      (arr : List Int) →
      (k : Nat) →
      (h_pre : precondition arr k) →
      Int)
    (result : Int) : Prop :=
  result = ((arr.take k).filter (fun x =>
    decide ((0 ≤ x ∧ x ≤ 99) ∨ (-9 ≤ x ∧ x < 0)))).sum

def problem_spec
    (implementation : List Int → Nat → Int)
    (arr : List Int)
    (k : Nat) : Prop :=
  ∀ h_pre : precondition arr k,
    postcondition arr k h_pre
      (fun arr k _ => implementation arr k)
      (implementation arr k)

end Spec

namespace Impl

def implementation (arr: List Int) (k: Nat) : Int :=
  ((arr.take k).filter (fun x : Int =>
    (0 ≤ x ∧ x ≤ 99) ∨ (-9 ≤ x ∧ x < 0))).sum

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
(k: Nat)
: Spec.problem_spec Impl.implementation arr k := by
  intro _
  rfl

end Proof

end P122
