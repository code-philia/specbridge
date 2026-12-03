import CleverImports

/-
Function: def find_max(words: List String) -> String

Write a function that accepts a list of strings.
The list contains different words. Return the word with maximum number
of unique characters. If multiple strings have maximum number of unique
characters, return the one which comes first in lexicographical order.
For an empty input list the Improved result is the empty string.
-/

namespace P158

def uniqueCharCount (s : String) : Nat :=
  s.toList.toFinset.card

namespace Spec

-- Ground-truth specification

def precondition
    (words : List String) : Prop :=
  words.Nodup

def postcondition
    (words : List String)
    (h_pre : precondition words)
    (implementation :
      (words : List String) →
      (h_pre : precondition words) →
      String)
    (result : String) : Prop :=
  (words.length = 0 → result = "") ∧
    (words.length ≠ 0 →
      result ∈ words ∧
      ∀ word ∈ words,
        uniqueCharCount word ≤ uniqueCharCount result ∧
        (uniqueCharCount word = uniqueCharCount result → result ≤ word))

def problem_spec
    (implementation : List String → String)
    (words : List String) : Prop :=
  ∀ h_pre : precondition words,
    postcondition words h_pre
      (fun words _ => implementation words)
      (implementation words)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (words: List String) : String :=
let unique_chars (string: String) :=
  uniqueCharCount string;
match words with
| [] => ""
| first :: rest =>
  rest.foldl
    (fun best word =>
      let best_count := unique_chars best;
      let word_count := unique_chars word;
      if best_count < word_count then
        word
      else if word_count < best_count then
        best
      else if word < best then
        word
      else
        best)
    first

private abbrev myUC (s : String) : Nat := uniqueCharCount s

private abbrev myStep (best word : String) : String :=
  if myUC best < myUC word then word
  else if myUC word < myUC best then best
  else if word < best then word
  else best

private lemma myStep_uc_ge_left (best word : String) :
    myUC best ≤ myUC (myStep best word) := by
  unfold myStep myUC
  split_ifs with h1 h2 h3
  · exact Nat.le_of_lt h1
  · exact le_refl _
  · exact Nat.le_of_not_lt h2
  · exact le_refl _

private lemma myStep_uc_ge_right (best word : String) :
    myUC word ≤ myUC (myStep best word) := by
  unfold myStep myUC
  split_ifs with h1 h2 h3
  · exact le_refl _
  · exact Nat.le_of_lt h2
  · exact le_refl _
  · exact Nat.le_of_not_lt h1

private lemma myStep_mem (best word : String) :
    myStep best word = best ∨ myStep best word = word := by
  unfold myStep; split_ifs <;> simp

private lemma myStep_eq_word_le (a b : String)
    (h : myStep a b = b) (hle : myUC b ≤ myUC a) : b ≤ a := by
  unfold myStep at h
  split_ifs at h with h1 h2 h3
  · omega
  · rw [← h] at h2; exact absurd h2 (lt_irrefl _)
  · exact le_of_lt h3
  · rw [← h]

private lemma myStep_eq_best_le (a b : String)
    (h : myStep a b = a) (hle : myUC a ≤ myUC b) : a ≤ b := by
  unfold myStep at h
  split_ifs at h with h1 h2 h3
  · rw [← h] at h1; exact absurd h1 (lt_irrefl _)
  · omega
  · rw [← h] at h3; exact absurd h3 (lt_irrefl _)
  · exact le_of_not_gt h3

private lemma foldl_invariant (acc : String) (lst : List String) :
    (lst.foldl myStep acc) ∈ (acc :: lst) ∧
    (∀ w ∈ (acc :: lst), myUC w ≤ myUC (lst.foldl myStep acc)) ∧
    (∀ w ∈ (acc :: lst), myUC w = myUC (lst.foldl myStep acc) → (lst.foldl myStep acc) ≤ w) := by
  induction lst generalizing acc with
  | nil =>
    refine ⟨List.mem_cons_self, ?_, ?_⟩
    · intro w hw; simp at hw; subst hw; exact le_refl _
    · intro w hw _; simp at hw; subst hw; exact le_refl _
  | cons hd tl ih =>
    simp only [List.foldl]
    obtain ⟨hmem, hmax, hlex⟩ := ih (myStep acc hd)
    have hge_acc : myUC acc ≤ myUC (myStep acc hd) := myStep_uc_ge_left acc hd
    have hge_hd : myUC hd ≤ myUC (myStep acc hd) := myStep_uc_ge_right acc hd
    have hstep_mem : myStep acc hd = acc ∨ myStep acc hd = hd := myStep_mem acc hd
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons] at hmem ⊢
      rcases hmem with h | hmem
      · rcases hstep_mem with hs | hs
        · left; rw [h, hs]
        · right; left; rw [h, hs]
      · right; right; exact hmem
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact Nat.le_trans hge_acc (hmax _ List.mem_cons_self)
      · exact Nat.le_trans hge_hd (hmax _ List.mem_cons_self)
      · exact hmax w (List.mem_cons.mpr (Or.inr hw))
    · intro w hw heq_w
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · -- acc was substituted by w
        have huc_step_eq : myUC (myStep w hd) = myUC (tl.foldl myStep (myStep w hd)) :=
          Nat.le_antisymm (hmax _ List.mem_cons_self) (heq_w ▸ hge_acc)
        have hres_le_step : tl.foldl myStep (myStep w hd) ≤ myStep w hd :=
          hlex _ List.mem_cons_self huc_step_eq
        rcases hstep_mem with hs | hs
        · calc tl.foldl myStep (myStep w hd) ≤ myStep w hd := hres_le_step
            _ = w := hs
        · have hle : hd ≤ w :=
            myStep_eq_word_le w hd hs
              (Nat.le_trans hge_hd (huc_step_eq ▸ heq_w.symm ▸ le_refl _))
          calc tl.foldl myStep (myStep w hd) ≤ myStep w hd := hres_le_step
            _ = hd := hs
            _ ≤ w := hle
      · -- hd was substituted by w
        have huc_step_eq : myUC (myStep acc w) = myUC (tl.foldl myStep (myStep acc w)) :=
          Nat.le_antisymm (hmax _ List.mem_cons_self) (heq_w ▸ hge_hd)
        have hres_le_step : tl.foldl myStep (myStep acc w) ≤ myStep acc w :=
          hlex _ List.mem_cons_self huc_step_eq
        rcases hstep_mem with hs | hs
        · have hle : acc ≤ w :=
            myStep_eq_best_le acc w hs
              (Nat.le_trans hge_acc (huc_step_eq ▸ heq_w.symm ▸ le_refl _))
          calc tl.foldl myStep (myStep acc w) ≤ myStep acc w := hres_le_step
            _ = acc := hs
            _ ≤ w := hle
        · calc tl.foldl myStep (myStep acc w) ≤ myStep acc w := hres_le_step
            _ = w := hs
      · exact hlex w (List.mem_cons.mpr (Or.inr hw)) heq_w

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(words: List String)
: Spec.problem_spec Impl.implementation words := by
  intro _
  unfold Spec.postcondition
  cases words with
  | nil => simp [implementation]
  | cons first rest =>
    have h := foldl_invariant first rest
    constructor
    · intro hzero; simp at hzero
    · intro _
      exact ⟨h.1, fun word hw => ⟨h.2.1 word hw, h.2.2 word hw⟩⟩

end Proof

end P158
