import CleverImports

/-
Function: def largest_smallest_integers(lst: List[int]) -> Tuple[ Optional[Int], Optional[Int] ]

Create a function that returns a tuple (a, b), where 'a' is
the largest of negative integers, and 'b' is the smallest
of positive integers in a list.
If there is no negative or positive integers, return them as None.
-/

namespace P136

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
      Option Int × Option Int)
    (result : Option Int × Option Int) : Prop :=
  (match result.1 with
    | none => ¬ (∃ i, i ∈ lst ∧ i < 0)
    | some a => a < 0 ∧ a ∈ lst ∧ ∀ i, i ∈ lst ∧ i < 0 → i ≤ a) ∧
    (match result.2 with
    | none => ¬ (∃ i, i ∈ lst ∧ 0 < i)
    | some b => 0 < b ∧ b ∈ lst ∧ ∀ i, i ∈ lst ∧ 0 < i → b ≤ i)

def problem_spec
    (implementation : List Int → Option Int × Option Int)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

def implementation (lst: List Int) : (Option Int × Option Int) :=
  lst.foldl
    (fun acc x =>
      let (largestNeg, smallestPos) := acc
      let largestNeg' :=
        if x < 0 then
          match largestNeg with
          | none => some x
          | some y => some (if y < x then x else y)
        else
          largestNeg
      let smallestPos' :=
        if 0 < x then
          match smallestPos with
          | none => some x
          | some y => some (if x < y then x else y)
        else
          smallestPos
      (largestNeg', smallestPos'))
    (none, none)

-- Invariant predicates
def negInv (a : Option Int) (seen : List Int) : Prop :=
  match a with
  | none => ∀ i ∈ seen, ¬(i < 0)
  | some v => v < 0 ∧ v ∈ seen ∧ ∀ i ∈ seen, i < 0 → i ≤ v

def posInv (b : Option Int) (seen : List Int) : Prop :=
  match b with
  | none => ∀ i ∈ seen, ¬(0 < i)
  | some v => 0 < v ∧ v ∈ seen ∧ ∀ i ∈ seen, 0 < i → v ≤ i

-- The fold step function
def foldStep (acc : Option Int × Option Int) (x : Int) : Option Int × Option Int :=
  let (largestNeg, smallestPos) := acc
  let largestNeg' :=
    if x < 0 then
      match largestNeg with
      | none => some x
      | some y => some (if y < x then x else y)
    else
      largestNeg
  let smallestPos' :=
    if 0 < x then
      match smallestPos with
      | none => some x
      | some y => some (if x < y then x else y)
    else
      smallestPos
  (largestNeg', smallestPos')

lemma impl_eq_foldl (lst : List Int) :
    implementation lst = lst.foldl foldStep (none, none) := rfl

lemma negInv_step (a : Option Int) (seen : List Int) (x : Int)
    (h : negInv a seen) :
    negInv (foldStep (a, none) x).1 (seen ++ [x]) := by
  unfold foldStep negInv at *
  simp only
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte]
    cases a with
    | none =>
      simp only
      constructor
      · exact hx
      constructor
      · simp
      · intro i hi_mem hi_neg
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact absurd hi_neg (h i h_seen)
        · subst h_x; exact le_refl _
    | some y =>
      simp only
      obtain ⟨hy_neg, hy_mem, hy_max⟩ := h
      by_cases hyx : y < x
      · simp only [hyx, ↓reduceIte]
        refine ⟨hx, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
        intro i hi_mem hi_neg
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact le_of_lt (lt_of_le_of_lt (hy_max i h_seen hi_neg) hyx)
        · subst h_x; exact le_refl _
      · simp only [hyx, ↓reduceIte]
        push_neg at hyx
        refine ⟨hy_neg, List.mem_append_left _ hy_mem, ?_⟩
        intro i hi_mem hi_neg
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact hy_max i h_seen hi_neg
        · subst h_x; exact hyx
  · push_neg at hx
    simp only [show ¬(x < 0) from not_lt.mpr hx, ↓reduceIte]
    cases a with
    | none =>
      simp only
      intro i hi_mem hi_neg
      simp [List.mem_append] at hi_mem
      rcases hi_mem with h_seen | h_x
      · exact h i h_seen hi_neg
      · subst h_x; exact absurd hi_neg (not_lt.mpr hx)
    | some y =>
      simp only
      obtain ⟨hy_neg, hy_mem, hy_max⟩ := h
      refine ⟨hy_neg, List.mem_append_left _ hy_mem, ?_⟩
      intro i hi_mem hi_neg
      simp [List.mem_append] at hi_mem
      rcases hi_mem with h_seen | h_x
      · exact hy_max i h_seen hi_neg
      · subst h_x; exact absurd hi_neg (not_lt.mpr hx)

lemma posInv_step (b : Option Int) (seen : List Int) (x : Int)
    (h : posInv b seen) :
    posInv (foldStep (none, b) x).2 (seen ++ [x]) := by
  unfold foldStep posInv at *
  simp only
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    cases b with
    | none =>
      simp only
      constructor
      · exact hx
      constructor
      · simp
      · intro i hi_mem hi_pos
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact absurd hi_pos (h i h_seen)
        · subst h_x; exact le_refl _
    | some y =>
      simp only
      obtain ⟨hy_pos, hy_mem, hy_min⟩ := h
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        refine ⟨hx, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
        intro i hi_mem hi_pos
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact le_of_lt (lt_of_lt_of_le hxy (hy_min i h_seen hi_pos))
        · subst h_x; exact le_refl _
      · simp only [hxy, ↓reduceIte]
        push_neg at hxy
        refine ⟨hy_pos, List.mem_append_left _ hy_mem, ?_⟩
        intro i hi_mem hi_pos
        simp [List.mem_append] at hi_mem
        rcases hi_mem with h_seen | h_x
        · exact hy_min i h_seen hi_pos
        · subst h_x; exact hxy
  · push_neg at hx
    simp only [show ¬(0 < x) from not_lt.mpr hx, ↓reduceIte]
    cases b with
    | none =>
      simp only
      intro i hi_mem hi_pos
      simp [List.mem_append] at hi_mem
      rcases hi_mem with h_seen | h_x
      · exact h i h_seen hi_pos
      · subst h_x; exact absurd hi_pos (not_lt.mpr hx)
    | some y =>
      simp only
      obtain ⟨hy_pos, hy_mem, hy_min⟩ := h
      refine ⟨hy_pos, List.mem_append_left _ hy_mem, ?_⟩
      intro i hi_mem hi_pos
      simp [List.mem_append] at hi_mem
      rcases hi_mem with h_seen | h_x
      · exact hy_min i h_seen hi_pos
      · subst h_x; exact absurd hi_pos (not_lt.mpr hx)

-- The foldStep preserves both invariants simultaneously
lemma foldStep_both (acc : Option Int × Option Int) (seen : List Int) (x : Int)
    (hn : negInv acc.1 seen) (hp : posInv acc.2 seen) :
    negInv (foldStep acc x).1 (seen ++ [x]) ∧
    posInv (foldStep acc x).2 (seen ++ [x]) := by
  constructor
  · have : (foldStep acc x).1 = (foldStep (acc.1, acc.2) x).1 := by simp
    rw [this]
    exact negInv_step acc.1 seen x hn
  · have : (foldStep acc x).2 = (foldStep (none, acc.2) x).2 := by
      unfold foldStep; simp
    rw [this]
    exact posInv_step acc.2 seen x hp

-- Main invariant: foldl preserves the invariants
lemma foldl_inv (l : List Int) (acc : Option Int × Option Int) (seen : List Int)
    (hn : negInv acc.1 seen) (hp : posInv acc.2 seen) :
    negInv (l.foldl foldStep acc).1 (seen ++ l) ∧
    posInv (l.foldl foldStep acc).2 (seen ++ l) := by
  induction l generalizing acc seen with
  | nil => simp; exact ⟨hn, hp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show seen ++ x :: xs = (seen ++ [x]) ++ xs by simp [List.append_assoc]]
    obtain ⟨hn', hp'⟩ := foldStep_both acc seen x hn hp
    exact ih (foldStep acc x) (seen ++ [x]) hn' hp'

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst := by
  intro h_pre
  unfold Spec.postcondition
  rw [impl_eq_foldl]
  have hinv := foldl_inv lst (none, none) []
    (by simp [negInv])
    (by simp [posInv])
  simp at hinv
  obtain ⟨hn, hp⟩ := hinv
  constructor
  · -- neg part: convert negInv to spec form
    unfold negInv at hn
    cases h : (lst.foldl foldStep (none, none)).1 with
    | none =>
      rw [h] at hn
      simp only
      intro ⟨i, hi_mem, hi_neg⟩
      exact hn i hi_mem hi_neg
    | some v =>
      rw [h] at hn
      simp only
      obtain ⟨hv_neg, hv_mem, hv_max⟩ := hn
      exact ⟨hv_neg, hv_mem, fun i ⟨hi_mem, hi_neg⟩ => hv_max i hi_mem hi_neg⟩
  · -- pos part: convert posInv to spec form
    unfold posInv at hp
    cases h : (lst.foldl foldStep (none, none)).2 with
    | none =>
      rw [h] at hp
      simp only
      intro ⟨i, hi_mem, hi_pos⟩
      exact hp i hi_mem hi_pos
    | some v =>
      rw [h] at hp
      simp only
      obtain ⟨hv_pos, hv_mem, hv_min⟩ := hp
      exact ⟨hv_pos, hv_mem, fun i ⟨hi_mem, hi_pos⟩ => hv_min i hi_mem hi_pos⟩

end Proof

end P136
