import CleverImports

/-
Function: def max_fill_count(grid : list[list[int]], capacity : int) -> int

Please write a function that sorts an array of non-negative integers according to
number of ones in their binary representation in ascending order.
For similar number of ones, sort based on decimal value.
-/

namespace P116

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Nat) : Prop :=
  True

def postcondition
    (lst : List Nat)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Nat) →
      (h_pre : precondition lst) →
      List Nat)
    (result : List Nat) : Prop :=
  (∀ x : Nat, lst.count x = result.count x) ∧
    result.length = lst.length ∧
    ∀ i j : Nat, i < j → j < result.length →
      let onesI := (Nat.digits 2 (result.get! i)).count 1
      let onesJ := (Nat.digits 2 (result.get! j)).count 1
      onesI < onesJ ∨
        (onesI = onesJ ∧ result.get! i ≤ result.get! j)

def problem_spec
    (implementation : List Nat → List Nat)
    (lst : List Nat) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def binaryOnes (n : Nat) : Nat := (Nat.digits 2 n).count 1

def implementation (lst: List Nat) : List Nat :=
  lst.mergeSort (fun a b =>
    if binaryOnes a = binaryOnes b then
      a ≤ b
    else
      binaryOnes a ≤ binaryOnes b)

-- Helper: the comparator used in implementation
private def myLe (a b : Nat) : Bool :=
  if binaryOnes a = binaryOnes b then a ≤ b else binaryOnes a ≤ binaryOnes b

private lemma impl_eq_mergeSort_myLe (lst : List Nat) :
    implementation lst = lst.mergeSort myLe := rfl

private lemma myLe_iff (a b : Nat) : myLe a b = true ↔
    (binaryOnes a = binaryOnes b ∧ a ≤ b) ∨
    (binaryOnes a ≠ binaryOnes b ∧ binaryOnes a ≤ binaryOnes b) := by
  unfold myLe; by_cases h : binaryOnes a = binaryOnes b <;> simp [h]

private lemma myLe_trans : ∀ a b c : Nat, myLe a b = true → myLe b c = true → myLe a c = true := by
  intro a b c hab hbc
  rw [myLe_iff] at *
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbc with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

private lemma myLe_total : ∀ a b : Nat, (myLe a b || myLe b a) = true := by
  intro a b
  simp only [Bool.or_eq_true]
  rw [myLe_iff, myLe_iff]
  by_cases h : binaryOnes a = binaryOnes b
  · rcases le_or_gt a b with h2 | h2
    · left; left; exact ⟨h, h2⟩
    · right; left; exact ⟨h.symm, by omega⟩
  · rcases le_or_gt (binaryOnes a) (binaryOnes b) with h2 | h2
    · left; right; exact ⟨h, h2⟩
    · right; right; exact ⟨Ne.symm h, by omega⟩

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Nat)
: Spec.problem_spec Impl.implementation lst
:= by
  intro h_pre
  unfold Spec.postcondition
  rw [impl_eq_mergeSort_myLe]
  refine ⟨?_, ?_, ?_⟩
  · -- count preservation
    intro x
    exact ((List.mergeSort_perm lst myLe).count_eq x).symm
  · -- length preservation
    exact (List.mergeSort_perm lst myLe).length_eq
  · -- sorted order
    intro i j hij hjlen
    have hsorted := List.sorted_mergeSort myLe_trans myLe_total lst
    rw [List.pairwise_iff_get] at hsorted
    have hi : i < (lst.mergeSort myLe).length := by omega
    have hj : j < (lst.mergeSort myLe).length := hjlen
    have hpair := hsorted ⟨i, hi⟩ ⟨j, hj⟩ (by simp; exact hij)
    simp only [List.get_eq_getElem] at hpair
    rw [myLe_iff] at hpair
    unfold binaryOnes at hpair
    simp only [List.get!_eq_getElem!]
    rw [getElem!_pos _ i hi, getElem!_pos _ j hj]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · left; omega

end Proof

end P116
