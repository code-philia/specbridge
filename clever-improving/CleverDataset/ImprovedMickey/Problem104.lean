import CleverImports

/-
Function: def unique_digits(x: List[nat]) -> List[nat]

Given a list of non-negative integers, keep every element whose decimal
digits are all odd and return them in increasing order. Zero has the even
digit 0 and is excluded.
-/

namespace P104

namespace Spec

-- Ground-truth specification

def precondition
    (x : List Nat) : Prop :=
  True

def postcondition
    (x : List Nat)
    (h_pre : precondition x)
    (implementation :
      (x : List Nat) →
      (h_pre : precondition x) →
      List Nat)
    (result : List Nat) : Prop :=
  let has_even_digits (i : Nat) : Bool :=
    (List.filter (fun d => decide (Even d))
      (if i = 0 then [0] else Nat.digits 10 i)).length > 0
  (List.Sorted Nat.le result) ∧
    (∀ i, i ∈ result ↔ (i ∈ x ∧ !(has_even_digits i)))

def problem_spec
    (implementation : List Nat → List Nat)
    (x : List Nat) : Prop :=
  ∀ h_pre : precondition x,
    postcondition x h_pre
      (fun x _ => implementation x)
      (implementation x)

end Spec

namespace Impl

def implementation (x: List Nat) : List Nat :=
  let has_even_digits (i: Nat): Bool :=
    (List.filter (fun d => decide (Even d))
      (if i = 0 then [0] else Nat.digits 10 i)).length > 0
  (x.filter (fun i => !(has_even_digits i))).mergeSort (fun a b => decide (a ≤ b))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x: List Nat)
: Spec.problem_spec Impl.implementation x
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  dsimp only
  refine ⟨?_, ?_⟩
  · -- sorted
    unfold List.Sorted
    apply List.Pairwise.imp _ (List.sorted_mergeSort
      (by intro a b c; simp [decide_eq_true_eq]; omega)
      (by intro a b; simp [Bool.or_eq_true, decide_eq_true_eq]; omega)
      _)
    intro a b h
    simp [decide_eq_true_eq] at h
    exact h
  · -- membership
    intro i
    simp [List.mem_mergeSort, List.mem_filter]

end Proof

end P104
