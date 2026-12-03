import CleverImports

/-
Function: def longest(strings: List[str]) -> Optional[str]

Out of list of strings, return the longest one. Return the first one in case of multiple
strings of the same length. Return None in case the input list is empty.

Public examples
longest([]) → None
longest(["a", "b", "c"]) → "a"
longest(["a", "bb", "ccc"]) → "ccc"
-/

namespace P012

namespace Spec

-- Ground-truth specification

def precondition
    (strings : List String) : Prop :=
  --spec
  True

def postcondition
    (strings : List String)
    (h_pre : precondition strings)
    (implementation :
      (strings : List String) →
      (h_pre : precondition strings) →
      Option String)
    (result : Option String) : Prop :=
  --spec
  if h : strings = [] then
      result = none
    else
      ∃ longest : String,
        result = some longest ∧
        ∃ (i : Nat) (hi : i < strings.length),
          strings.get ⟨i, hi⟩ = longest ∧
          (∀ s : String, s ∈ strings → s.length ≤ longest.length) ∧
          (∀ (j : Nat) (hj : j < strings.length),
            (strings.get ⟨j, hj⟩).length = longest.length → i ≤ j)

def problem_spec
    (implementation : List String → Option String)
    (strings : List String) : Prop :=
  ∀ h_pre : precondition strings,
    postcondition strings h_pre
      (fun strings _ => implementation strings)
      (implementation strings)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (strings: List String) : Option String :=
match strings with
| [] => none
| s :: ss => some <| ss.foldl (fun longest current =>
    if longest.length < current.length then current else longest) s

end Impl

namespace Proof

def foldl_inv (acc : String) (processed : List String) : Prop :=
  ∃ i, i < processed.length ∧
    processed[i]! = acc ∧
    (∀ s, s ∈ processed → s.length ≤ acc.length) ∧
    (∀ j, j < i → processed[j]!.length < acc.length)

-- Helper: getElem! of append left
lemma getElem!_append_left' (l1 l2 : List String) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  have h1 : i < (l1 ++ l2).length := by simp; omega
  conv_lhs => rw [getElem!_pos (l1 ++ l2) i h1]
  conv_rhs => rw [getElem!_pos l1 i h]
  exact List.getElem_append_left h

-- Helper: getElem! of append right (at index = l1.length)
lemma getElem!_append_right' (l1 l2 : List String) (i : Nat) (h1 : l1.length ≤ i)
    (h2 : i < (l1 ++ l2).length) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  have h3 : i - l1.length < l2.length := by simp at h2; omega
  conv_lhs => rw [getElem!_pos (l1 ++ l2) i h2]
  conv_rhs => rw [getElem!_pos l2 (i - l1.length) h3]
  exact List.getElem_append_right h1

-- Helper: getElem! gives a member
lemma getElem!_mem' (l : List String) (i : Nat) (h : i < l.length) : l[i]! ∈ l := by
  have : l[i]! = l[i] := getElem!_pos l i h
  rw [this]
  exact List.getElem_mem h

-- The foldl step preserves the invariant
lemma foldl_step (acc : String) (processed : List String) (current : String)
    (h : foldl_inv acc processed) :
    foldl_inv (if acc.length < current.length then current else acc) (processed ++ [current]) := by
  obtain ⟨i, hi_lt, hi_eq, hi_all, hi_before⟩ := h
  by_cases hlt : acc.length < current.length
  · -- current becomes the new best
    simp only [hlt, ite_true]
    refine ⟨processed.length, by simp, ?_, ?_, ?_⟩
    · -- processed[processed.length]! = current
      rw [getElem!_append_right' processed [current] processed.length (le_refl _) (by simp)]
      simp
    · -- all elements have length ≤ current.length
      intro s hs
      simp [List.mem_append] at hs
      cases hs with
      | inl hs =>
        have := hi_all s hs
        omega
      | inr hs =>
        simp at hs
        simp [hs]
    · -- all elements before processed.length have length < current.length
      intro j hj
      rw [getElem!_append_left' processed [current] j hj]
      have := hi_all (processed[j]!) (getElem!_mem' processed j hj)
      omega
  · -- acc stays the best
    simp only [hlt, ite_false]
    refine ⟨i, by simp; omega, ?_, ?_, ?_⟩
    · -- (processed ++ [current])[i]! = acc
      rw [getElem!_append_left' processed [current] i hi_lt]
      exact hi_eq
    · -- all elements have length ≤ acc.length
      intro s hs
      simp [List.mem_append] at hs
      cases hs with
      | inl hs => exact hi_all s hs
      | inr hs =>
        simp at hs
        simp [hs]
        omega
    · -- all elements before i have length < acc.length
      intro j hj
      have hj_lt : j < processed.length := by omega
      rw [getElem!_append_left' processed [current] j hj_lt]
      exact hi_before j hj

-- The foldl over a list, starting from acc with processed invariant, gives a valid result
lemma foldl_maintains_inv (acc : String) (processed rest : List String)
    (h : foldl_inv acc processed) :
    foldl_inv (rest.foldl (fun longest current =>
      if longest.length < current.length then current else longest) acc)
      (processed ++ rest) := by
  induction rest generalizing acc processed with
  | nil =>
    simp
    exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [show processed ++ x :: xs = (processed ++ [x]) ++ xs by simp]
    apply ih
    exact foldl_step acc processed x h

-- Base case: single element satisfies the invariant
lemma foldl_base (s : String) : foldl_inv s [s] := by
  exact ⟨0, by simp, by simp, by simp, by simp⟩

theorem correctness
(strings: List String)
: Spec.problem_spec Impl.implementation strings := by
  intro h_pre
  unfold Spec.postcondition
  cases strings with
  | nil => simp [Impl.implementation]
  | cons s ss =>
    simp only [Impl.implementation, List.cons_ne_nil, ↓reduceIte]
    let f := fun (longest current : String) =>
      if longest.length < current.length then current else longest
    have hmain : foldl_inv (ss.foldl f s) ([s] ++ ss) :=
      foldl_maintains_inv s [s] ss (foldl_base s)
    obtain ⟨i, hi, hget, hall, hbefore⟩ := hmain
    have hi' : i < (s :: ss).length := by simpa using hi
    refine ⟨ss.foldl f s, rfl, i, ?_, ?_, ?_, ?_⟩
    · exact hi'
    · have hget' := hget
      rw [getElem!_pos ([s] ++ ss) i hi] at hget'
      simpa using hget'
    · simpa using hall
    · intro j hj
      intro hjeq
      by_contra hnot
      have hji : j < i := Nat.lt_of_not_ge hnot
      have hstrict := hbefore j hji
      have hlt : (s :: ss)[j]!.length <
          (ss.foldl f s).length := hstrict
      have hlt' : ((s :: ss).get ⟨j, hj⟩).length <
          (ss.foldl f s).length := by
        have hh := hbefore j hji
        rw [getElem!_pos ([s] ++ ss) j (by omega)] at hh
        simpa using hh
      exact (not_lt_of_ge (le_of_eq hjeq.symm)) hlt'

end Proof

end P012
