import CleverImports

/-
Function: def anti_shuffle(s : str) -> str

"""
Write a function that takes a string and returns an ordered version of it.
Ordered version of string, is a string where all words (separated by space)
are replaced by a new word where all the characters arranged in
ascending order based on ascii value.
Note: You should keep the order of words and blank spaces in the sentence.
-/

namespace P086

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  True

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      String)
    (result : String) : Prop :=
  result.data.length = s.data.length ∧
  (∀ i, i < s.data.length → (result.data[i]! = ' ' ↔ s.data[i]! = ' ')) ∧
  let words := result.split (fun c => c = ' ');
  let s_words := s.split (fun c => c = ' ');
  s_words.length = words.length ∧
  ∀ i, i < words.length →
    words[i]!.data.length = s_words[i]!.data.length ∧
    (∀ c, words[i]!.data.count c = s_words[i]!.data.count c) ∧
    List.Sorted Nat.le (words[i]!.data.map (fun c => c.val.toNat))


def problem_spec
    (implementation : String → String)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def insertSortedChar (c : Char) : List Char → List Char
| [] => [c]
| d :: ds =>
  if c.val.toNat ≤ d.val.toNat then
    c :: d :: ds
  else
    d :: insertSortedChar c ds

def sortCharsAscii (chars : List Char) : List Char :=
  chars.foldr insertSortedChar []

def antiShuffleChars : List Char → List Char → List Char
| [], currentWord => sortCharsAscii currentWord
| c :: cs, currentWord =>
  if c = ' ' then
    sortCharsAscii currentWord ++ [' '] ++ antiShuffleChars cs []
  else
    antiShuffleChars cs (c :: currentWord)

def implementation (s: String) : String :=
  (antiShuffleChars s.data []).asString

-- Helper lemmas

lemma insertSortedChar_perm (c : Char) (l : List Char) :
    (insertSortedChar c l).Perm (c :: l) := by
  induction l with
  | nil => simp [insertSortedChar]
  | cons d ds ih =>
    simp only [insertSortedChar]
    split_ifs with h
    · exact List.Perm.refl _
    · exact (List.Perm.cons d ih).trans (List.Perm.swap c d ds)

lemma sortCharsAscii_perm (l : List Char) :
    (sortCharsAscii l).Perm l := by
  induction l with
  | nil => simp [sortCharsAscii]
  | cons c cs ih =>
    simp only [sortCharsAscii, List.foldr]
    exact (insertSortedChar_perm c (sortCharsAscii cs)).trans (List.Perm.cons c ih)

lemma sortCharsAscii_no_space (l : List Char) (hl : ∀ x ∈ l, x ≠ ' ') :
    ∀ x ∈ sortCharsAscii l, x ≠ ' ' := by
  intro x hx; exact hl x ((sortCharsAscii_perm l).mem_iff.mp hx)

lemma insertSortedChar_mem (c d : Char) (l : List Char) :
    d ∈ insertSortedChar c l ↔ d = c ∨ d ∈ l := by
  constructor
  · intro h
    have := (insertSortedChar_perm c l).mem_iff.mp h
    simp [List.mem_cons] at this; exact this
  · intro h
    apply (insertSortedChar_perm c l).mem_iff.mpr
    simp [List.mem_cons]; exact h

lemma insertSortedChar_length (c : Char) (l : List Char) :
    (insertSortedChar c l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertSortedChar]
  | cons d ds ih =>
    simp only [insertSortedChar]
    split_ifs <;> simp [ih]

lemma sortCharsAscii_length (l : List Char) :
    (sortCharsAscii l).length = l.length := by
  induction l with
  | nil => simp [sortCharsAscii]
  | cons c cs ih =>
    unfold sortCharsAscii; simp only [List.foldr]
    rw [insertSortedChar_length]
    change (sortCharsAscii cs).length + 1 = cs.length + 1; omega

lemma insertSortedChar_sorted (c : Char) (l : List Char)
    (h : List.Sorted Nat.le (l.map (fun x => x.val.toNat))) :
    List.Sorted Nat.le ((insertSortedChar c l).map (fun x => x.val.toNat)) := by
  induction l with
  | nil => simp [insertSortedChar, List.Sorted]
  | cons d ds ih =>
    simp only [insertSortedChar]
    split_ifs with hle
    · simp only [List.map]
      simp only [List.map, List.sorted_cons] at h
      obtain ⟨hd, hds⟩ := h
      apply List.sorted_cons.mpr
      constructor
      · intro x hx
        simp only [List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact hle
        · exact Nat.le_trans hle (hd y.val.toNat (List.mem_map_of_mem hy))
      · exact List.sorted_cons.mpr ⟨hd, hds⟩
    · simp only [List.map, List.sorted_cons] at h ⊢
      obtain ⟨hd, hds⟩ := h
      constructor
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [insertSortedChar_mem] at hy
        rcases hy with rfl | hy
        · exact Nat.le_of_lt (Nat.lt_of_not_le hle)
        · exact hd y.val.toNat (List.mem_map_of_mem hy)
      · exact ih hds

lemma sortCharsAscii_sorted (l : List Char) :
    List.Sorted Nat.le ((sortCharsAscii l).map (fun c => c.val.toNat)) := by
  induction l with
  | nil => simp [sortCharsAscii, List.Sorted]
  | cons c cs ih =>
    simp only [sortCharsAscii, List.foldr]
    exact insertSortedChar_sorted c _ ih

lemma sortCharsAscii_perm_eq (l1 l2 : List Char) (h : l1.Perm l2) :
    sortCharsAscii l1 = sortCharsAscii l2 := by
  have hperm : (sortCharsAscii l1).Perm (sortCharsAscii l2) :=
    (sortCharsAscii_perm l1).trans (h.trans (sortCharsAscii_perm l2).symm)
  have hmap_perm : (sortCharsAscii l1).map (fun c => c.val.toNat) |>.Perm
                   ((sortCharsAscii l2).map (fun c => c.val.toNat)) :=
    hperm.map _
  have heq_map : (sortCharsAscii l1).map (fun c => c.val.toNat) =
                 (sortCharsAscii l2).map (fun c => c.val.toNat) := by
    haveI : IsAntisymm ℕ Nat.le := ⟨fun a b h1 h2 => Nat.le_antisymm h1 h2⟩
    exact List.eq_of_perm_of_sorted hmap_perm
      (sortCharsAscii_sorted l1) (sortCharsAscii_sorted l2)
  exact List.map_injective_iff.mpr (fun a b hab => Char.eq_of_val_eq (UInt32.ext hab)) heq_map

lemma sortCharsAscii_count (c : Char) (l : List Char) :
    (sortCharsAscii l).count c = l.count c :=
  (sortCharsAscii_perm l).count_eq c

lemma antiShuffleChars_length (cs : List Char) (acc : List Char) :
    (antiShuffleChars cs acc).length = cs.length + acc.length := by
  induction cs generalizing acc with
  | nil => simp [antiShuffleChars, sortCharsAscii_length]
  | cons c rest ih =>
    simp only [antiShuffleChars]
    split_ifs with hspace
    · simp only [List.length_append, List.length_singleton]
      rw [ih, sortCharsAscii_length]; simp; omega
    · rw [ih]; simp; omega

-- getElem! helper lemmas
lemma getElem!_append_space_at (l1 rest : List Char) :
    (l1 ++ [' '] ++ rest)[l1.length]! = ' ' := by
  induction l1 with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons]
    conv_lhs => rw [show cs.length + 1 = (cs.length) + 1 from rfl]
    rw [List.getElem!_cons_succ]; exact ih

lemma getElem!_append_space_right (l1 rest : List Char) (i : Nat) (h : i > l1.length) :
    (l1 ++ [' '] ++ rest)[i]! = rest[i - l1.length - 1]! := by
  induction l1 generalizing i with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.singleton_append] at h ⊢
    conv_lhs => rw [show i = (i - 1) + 1 from by omega]
    rw [List.getElem!_cons_succ]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons] at h ⊢
    conv_lhs => rw [show i = (i - 1) + 1 from by omega]
    rw [List.getElem!_cons_succ]
    rw [ih (i - 1) (by omega)]
    congr 1; omega

lemma getElem!_append_left_lt (l1 l2 : List Char) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  have h2 : i < (l1 ++ l2).length := by simp; omega
  rw [getElem!_pos (l1 ++ l2) i h2, getElem!_pos l1 i h]
  exact List.getElem_append_left h

lemma getElem!_mem_of_lt (l : List Char) (i : Nat) (h : i < l.length) : l[i]! ∈ l := by
  have : l[i]! = l[i] := getElem!_pos l i h
  rw [this]; exact List.getElem_mem h

-- Space preservation lemma
lemma antiShuffleChars_space (cs : List Char) (acc : List Char)
    (hacc : ∀ x ∈ acc, x ≠ ' ') (i : Nat)
    (hi : i < (antiShuffleChars cs acc).length) :
    (antiShuffleChars cs acc)[i]! = ' ' ↔
    (i ≥ acc.length ∧ cs[i - acc.length]! = ' ') := by
  induction cs generalizing acc i with
  | nil =>
    simp only [antiShuffleChars]
    rw [antiShuffleChars_length] at hi; simp at hi
    constructor
    · intro h
      exfalso
      exact sortCharsAscii_no_space acc hacc _
        (getElem!_mem_of_lt _ _ (by rwa [sortCharsAscii_length])) h
    · intro ⟨hge, _⟩; omega
  | cons c rest ih =>
    simp only [antiShuffleChars]
    split_ifs with hspace
    · rw [antiShuffleChars_length] at hi
      simp only [List.length_cons] at hi
      by_cases hi1 : i < acc.length
      · have hlt : i < (sortCharsAscii acc).length := by rwa [sortCharsAscii_length]
        have hget : (sortCharsAscii acc ++ [' '] ++ antiShuffleChars rest [])[i]! =
                    (sortCharsAscii acc)[i]! := by
          rw [show sortCharsAscii acc ++ [' '] ++ antiShuffleChars rest [] =
              sortCharsAscii acc ++ ([' '] ++ antiShuffleChars rest []) from by simp]
          exact getElem!_append_left_lt _ _ _ hlt
        rw [hget]
        constructor
        · intro h
          exfalso
          exact sortCharsAscii_no_space acc hacc _ (getElem!_mem_of_lt _ _ hlt) h
        · intro ⟨hge, _⟩; omega
      · push_neg at hi1
        by_cases hi2 : i = acc.length
        · subst hi2
          have hkey : (sortCharsAscii acc ++ [' '] ++ antiShuffleChars rest [])[acc.length]! = ' ' := by
            rw [← sortCharsAscii_length acc]
            exact getElem!_append_space_at _ _
          rw [hkey]
          simp only [ge_iff_le, le_refl, true_and, Nat.sub_self, List.getElem!_cons_zero]
          exact ⟨fun _ => hspace, fun _ => trivial⟩
        · have hi3 : i > acc.length := by omega
          have hkey : (sortCharsAscii acc ++ [' '] ++ antiShuffleChars rest [])[i]! =
                      (antiShuffleChars rest [])[i - acc.length - 1]! := by
            rw [← sortCharsAscii_length acc]
            exact getElem!_append_space_right _ _ _ (by rwa [sortCharsAscii_length])
          rw [hkey]
          rw [ih [] (by simp) (i - acc.length - 1) (by
            simp [antiShuffleChars_length]; omega)]
          simp only [List.length_nil, Nat.sub_zero, ge_iff_le, Nat.zero_le, true_and]
          constructor
          · intro h
            refine ⟨by omega, ?_⟩
            conv_lhs => rw [show i - acc.length = (i - acc.length - 1) + 1 from by omega]
            rw [List.getElem!_cons_succ]; exact h
          · intro ⟨_, h⟩
            have : (c :: rest)[i - acc.length]! = rest[i - acc.length - 1]! := by
              conv_lhs => rw [show i - acc.length = (i - acc.length - 1) + 1 from by omega]
              rw [List.getElem!_cons_succ]
            rw [this] at h; exact h
    · have hlen_eq : (antiShuffleChars (c :: rest) acc).length =
                     (antiShuffleChars rest (c :: acc)).length := by
        simp [antiShuffleChars_length]; omega
      rw [ih (c :: acc) (by
        intro x hx
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact hspace
        | inr h => exact hacc x h) i (by rwa [← hlen_eq])]
      simp only [List.length_cons]
      constructor
      · intro ⟨hge, hcs⟩
        refine ⟨by omega, ?_⟩
        have key : (c :: rest)[i - acc.length]! = rest[i - acc.length - 1]! := by
          conv_lhs => rw [show i - acc.length = (i - acc.length - 1) + 1 from by omega]
          rw [List.getElem!_cons_succ]
        rw [key]; convert hcs using 2
      · intro ⟨hge, hcs⟩
        have hge2 : i ≥ acc.length + 1 := by
          by_contra h
          push_neg at h
          have : i = acc.length := by omega
          subst this
          simp at hcs
          exact hspace hcs
        refine ⟨by omega, ?_⟩
        have key : (c :: rest)[i - acc.length]! = rest[i - acc.length - 1]! := by
          conv_lhs => rw [show i - acc.length = (i - acc.length - 1) + 1 from by omega]
          rw [List.getElem!_cons_succ]
        rw [key] at hcs; convert hcs using 2

-- Structural lemma: splitOnP of antiShuffleChars
lemma splitOnP_no_space (l : List Char) (h : ∀ x ∈ l, x ≠ ' ') :
    List.splitOnP (· = ' ') l = [l] := by
  induction l with
  | nil => simp [List.splitOnP_nil]
  | cons c cs ih =>
    rw [List.splitOnP_cons]
    have hc : ¬ c = ' ' := h c (by simp)
    simp only [decide_eq_true_eq, hc, if_false]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [List.modifyHead]

lemma splitOnP_append_sep (l1 l2 : List Char)
    (h1 : ∀ x ∈ l1, x ≠ ' ') :
    List.splitOnP (· = ' ') (l1 ++ [' '] ++ l2) =
    [l1] ++ List.splitOnP (· = ' ') l2 := by
  induction l1 with
  | nil => simp [List.splitOnP_cons]
  | cons c cs ih =>
    simp only [List.cons_append]
    rw [List.splitOnP_cons]
    have hc : ¬ c = ' ' := h1 c (by simp)
    simp only [decide_eq_true_eq, hc, if_false]
    rw [ih (fun x hx => h1 x (by simp [hx]))]
    simp [List.modifyHead]

lemma antiShuffleChars_splitOnP (cs : List Char) (acc : List Char)
    (hacc : ∀ x ∈ acc, x ≠ ' ') :
    List.splitOnP (· = ' ') (antiShuffleChars cs acc) =
    ((List.splitOnP (· = ' ') cs).modifyHead (acc ++ ·)).map sortCharsAscii := by
  induction cs generalizing acc with
  | nil =>
    simp only [antiShuffleChars]
    rw [splitOnP_no_space (sortCharsAscii acc) (sortCharsAscii_no_space acc hacc)]
    simp [List.splitOnP_nil, List.modifyHead]
  | cons c rest ih =>
    simp only [antiShuffleChars]
    split_ifs with hspace
    · rw [splitOnP_append_sep (sortCharsAscii acc) _ (sortCharsAscii_no_space acc hacc)]
      rw [ih [] (by simp)]
      rw [List.splitOnP_cons]
      simp only [decide_eq_true_eq, hspace, if_true]
      simp only [List.modifyHead]
      cases h : List.splitOnP (· = ' ') rest with
      | nil => exact absurd h (List.splitOnP_ne_nil _ _)
      | cons w ws => simp
    · rw [ih (c :: acc) (by
        intro x hx
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact hspace
        | inr h => exact hacc x h)]
      rw [List.splitOnP_cons]
      simp only [decide_eq_true_eq, hspace, if_false]
      cases h : List.splitOnP (· = ' ') rest with
      | nil => exact absurd h (List.splitOnP_ne_nil _ _)
      | cons w ws =>
        simp [List.modifyHead]
        apply sortCharsAscii_perm_eq
        have h1 : (acc ++ c :: w).Perm ((c :: w) ++ acc) := List.perm_append_comm
        have h2 : ((c :: w) ++ acc).Perm (c :: (w ++ acc)) := by simp
        have h3 : (c :: (w ++ acc)).Perm (c :: (acc ++ w)) := List.Perm.cons c List.perm_append_comm
        exact (h1.trans (h2.trans h3)).symm

-- getElem! for mapped lists
lemma getElem!_map_String_mk (l : List (List Char)) (i : Nat) :
    (l.map String.mk)[i]! = String.mk (l[i]!) := by
  apply String.ext
  change (l.map String.mk)[i]!.data = l[i]!
  induction l generalizing i with
  | nil => rfl
  | cons h t ih =>
    cases i with
    | zero => rfl
    | succ n =>
      simp only [List.map_cons, List.getElem!_cons_succ]
      exact ih n

lemma getElem!_map_sortCharsAscii (l : List (List Char)) (i : Nat) :
    (l.map sortCharsAscii)[i]! = sortCharsAscii (l[i]!) := by
  induction l generalizing i with
  | nil => rfl
  | cons h t ih =>
    cases i with
    | zero => rfl
    | succ n =>
      simp only [List.map_cons, List.getElem!_cons_succ]
      exact ih n

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  unfold Spec.postcondition implementation
  -- result.data = antiShuffleChars s.data []
  have hdata : (antiShuffleChars s.data []).asString.data = antiShuffleChars s.data [] := rfl
  -- splitOnP for result and s
  have hsplit_result : (antiShuffleChars s.data []).asString.split (fun c => c = ' ') =
      (List.splitOnP (fun c => decide (c = ' ')) (antiShuffleChars s.data [])).map String.mk := by
    exact String.split_of_valid _ _
  have hsplit_s : s.split (fun c => c = ' ') =
      (List.splitOnP (fun c => decide (c = ' ')) s.data).map String.mk := by
    exact String.split_of_valid _ _
  -- splitOnP of antiShuffleChars
  have hstruct : List.splitOnP (fun c => decide (c = ' ')) (antiShuffleChars s.data []) =
      (List.splitOnP (fun c => decide (c = ' ')) s.data).map sortCharsAscii := by
    have := antiShuffleChars_splitOnP s.data [] (by simp)
    simp only [List.modifyHead, List.nil_append] at this
    rw [this]
    congr 1
    cases List.splitOnP (fun c => decide (c = ' ')) s.data <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: length preserved
    rw [hdata, antiShuffleChars_length]; simp
  · -- Part 2: space positions preserved
    intro i hi
    rw [hdata]
    rw [antiShuffleChars_space s.data [] (by simp) i (by
      rw [antiShuffleChars_length]; simp; exact hi)]
    simp
  · -- Part 3: word count
    rw [hsplit_result, hsplit_s, hstruct]
    simp [List.length_map]
  · -- Part 4: word properties
    rw [hsplit_result, hsplit_s, hstruct]
    intro i hi
    simp only [List.length_map] at hi
    rw [getElem!_map_String_mk, getElem!_map_String_mk, getElem!_map_sortCharsAscii]
    -- (String.mk l).data = l by rfl, so the goal reduces to properties of sortCharsAscii
    refine ⟨?_, ?_, ?_⟩
    · rw [sortCharsAscii_length]
    · intro c; rw [sortCharsAscii_count]
    · exact sortCharsAscii_sorted _

end Proof

end P086
