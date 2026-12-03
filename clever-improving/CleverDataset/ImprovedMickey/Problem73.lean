import CleverImports

/-
Function: def smallest_change(arr: List[int]) -> int

Given an array arr of integers, find the minimum number of elements that
need to be changed to make the array palindromic. A palindromic array is an array that
is read the same backwards and forwards. In one change, you can change one element to any other element.

Public examples
smallest_change([1, 2, 3, 5, 4, 7, 9, 6]) → 4
smallest_change([1, 2, 3, 4, 3, 2, 2]) → 1
smallest_change([1, 2, 3, 2, 1]) → 0
-/

namespace P073

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  True

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      Int)
    (result : Int) : Prop :=
  let changes_needed (arr1 : List Int) (arr2 : List Int) : Nat :=
    ((List.finRange arr1.length).filter (fun idx => arr1[idx]? ≠ arr2[idx]?)).length
  (∃ palin : List Int,
      palin.length = arr.length ∧
      List.Palindrome palin ∧
      result = changes_needed arr palin) ∧
    (∀ palin : List Int,
      palin.length = arr.length →
      List.Palindrome palin →
      result ≤ changes_needed arr palin)

def problem_spec
    (implementation : List Int → Int)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (arr: List Int) : Int :=
((List.range (arr.length / 2)).filter
  (fun i => arr[i]? != arr[arr.length - 1 - i]?)).length

private def pairs (n : Nat) (f : Nat → Int) : Finset Nat :=
  (Finset.range (n / 2)).filter (fun i => f i ≠ f (n - 1 - i))

private def changed (n : Nat) (f g : Nat → Int) : Finset Nat :=
  (Finset.range n).filter (fun i => f i ≠ g i)

private def mirror (n : Nat) (f : Nat → Int) (i : Nat) : Int :=
  if i < n / 2 then f i else f (n - 1 - i)

private lemma mirror_symmetric (n : Nat) (f : Nat → Int) (i : Nat) (hi : i < n) :
    mirror n f (n - 1 - i) = mirror n f i := by
  unfold mirror
  have hrev : n - 1 - (n - 1 - i) = i := by omega
  rw [hrev]
  split_ifs <;> first | rfl | (congr 1 <;> omega)

-- Each unequal mirrored pair requires a change at one of its two positions.
private lemma pair_lower_bound (n : Nat) (f g : Nat → Int)
    (hg : ∀ i, i < n → g (n - 1 - i) = g i) :
    (pairs n f).card ≤ (changed n f g).card := by
  let pick := fun i => if f i = g i then n - 1 - i else i
  apply Finset.card_le_card_of_injOn pick
  · intro i hi
    obtain ⟨hi, hpair⟩ := Finset.mem_filter.mp hi
    have hi := Finset.mem_range.mp hi
    have hin : i < n := by omega
    apply Finset.mem_filter.mpr
    dsimp [pick]
    split_ifs with h
    · refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro heq
      apply hpair
      exact h.trans ((hg i hin).symm.trans heq.symm)
    · exact ⟨Finset.mem_range.mpr hin, h⟩
  · intro i hi j hj heq
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp [pick] at heq
    split_ifs at heq <;> omega

-- Copying the first half to the second changes exactly the unequal pairs.
private lemma mirror_upper_bound (n : Nat) (f : Nat → Int) :
    (changed n f (mirror n f)).card ≤ (pairs n f).card := by
  apply Finset.card_le_card_of_injOn (fun i => n - 1 - i)
  · intro i hi
    obtain ⟨hi, hchange⟩ := Finset.mem_filter.mp hi
    have hi := Finset.mem_range.mp hi
    have hhalf : ¬ i < n / 2 := by
      intro h
      exact hchange (by simp [mirror, h])
    have hrhalf : n - 1 - i < n / 2 := by
      by_contra h
      have hmid : n - 1 - i = i := by omega
      exact hchange (by simp [mirror, hhalf, hmid])
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hrhalf, ?_⟩
    have hrev : n - 1 - (n - 1 - i) = i := by omega
    rw [hrev]
    simpa [mirror, hhalf, ne_comm] using hchange
  · intro i hi j hj heq
    have hi := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    change n - 1 - i = n - 1 - j at heq
    omega

private lemma finRange_count (n : Nat) (p : Nat → Bool) :
    ((List.finRange n).filter (fun (i : Fin n) => p i.val)).length =
      ((Finset.range n).filter (fun i => p i = true)).card := by
  have h := congrArg (fun l : List Nat => (l.filter p).length) (List.map_coe_finRange n)
  simp only [List.filter_map, List.length_map, Function.comp_def] at h
  rw [h, ← List.toFinset_card_of_nodup (List.nodup_range.filter p),
    List.toFinset_filter, List.toFinset_range]

private lemma changes_eq (xs ys : List Int) (h : ys.length = xs.length) :
    ((List.finRange xs.length).filter (fun i => xs[i]? ≠ ys[i]?)).length =
      (changed xs.length (fun i => xs[i]!) (fun i => ys[i]!)).card := by
  simp only [Fin.getElem?_fin]
  rw [finRange_count xs.length (fun i => decide (xs[i]? ≠ ys[i]?))]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hi := Finset.mem_range.mp hi
  have hj : i < ys.length := by omega
  simp [List.getElem?_eq_getElem, getElem!_pos, hi, hj]

private lemma implementation_eq (xs : List Int) :
    implementation xs = (pairs xs.length (fun i => xs[i]!)).card := by
  unfold implementation
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]
  congr 2
  apply Finset.filter_congr
  intro i hi
  have hi := Finset.mem_range.mp hi
  have hil : i < xs.length := by omega
  have hir : xs.length - 1 - i < xs.length := by omega
  simp [List.getElem?_eq_getElem, getElem!_pos, hil, hir]

private lemma palindrome_mirror (xs : List Int) (hp : List.Palindrome xs)
    (i : Nat) (hi : i < xs.length) : xs[xs.length - 1 - i]! = xs[i]! := by
  have h := congrArg (fun l : List Int => l[i]!) hp.reverse_eq
  have hir : xs.length - 1 - i < xs.length := by omega
  simpa [getElem!_pos, hi, hir, List.getElem_reverse] using h

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr
:= by
  intro _
  unfold Spec.postcondition
  let n := arr.length
  let f : Nat → Int := fun i => arr[i]!
  let palin := List.ofFn (fun i : Fin n => mirror n f i)
  have hlen : palin.length = n := List.length_ofFn
  have hget : ∀ i, i < n → palin[i]! = mirror n f i := by
    intro i hi
    simp [palin, getElem!_pos, hi]
  have hpal : List.Palindrome palin := by
    apply List.Palindrome.of_reverse_eq
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_reverse]
      have hin : i < n := by simpa [hlen] using hj
      have hir : n - 1 - i < n := by omega
      have hsym := mirror_symmetric n f i hin
      simpa [palin, List.getElem_ofFn, hlen] using hsym
  have hchanges : changed n f (fun i => palin[i]!) = changed n f (mirror n f) := by
    apply Finset.filter_congr
    intro i hi
    dsimp only
    rw [hget i (Finset.mem_range.mp hi)]
  have heq : (pairs n f).card = (changed n f (mirror n f)).card :=
    Nat.le_antisymm (pair_lower_bound n f (mirror n f) (mirror_symmetric n f))
      (mirror_upper_bound n f)
  constructor
  · refine ⟨palin, hlen, hpal, ?_⟩
    dsimp only
    rw [implementation_eq, changes_eq arr palin hlen]
    change ((pairs n f).card : Int) = (changed n f (fun i => palin[i]!)).card
    rw [hchanges, heq]
  · intro ys hys hp
    dsimp only
    rw [implementation_eq, changes_eq arr ys hys]
    exact_mod_cast pair_lower_bound n f (fun i => ys[i]!) (by
      intro i hi
      simpa [hys] using palindrome_mirror ys hp i (by omega))

end Proof

end P073
