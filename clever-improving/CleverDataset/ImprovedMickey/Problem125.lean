import CleverImports

/-
Function: def minPath(grid, k)

Given a grid with N rows and N columns (N >= 2) and a positive integer k,
each cell of the grid contains a value. Every integer in the range [1, N * N]
inclusive appears exactly once on the cells of the grid.

Return the list of values on the lexicographically smallest path visiting
exactly k cells. Start at any cell and move between cells that share an
edge, staying in the grid. A cell may be visited more than once. Compare
two paths by the values at the first position where they differ. The
minimum value list is unique.\n\nFor the grid [[1,2,3], [4,5,6], [7,8,9]] and k = 3, the result is [1,2,1].
-/

namespace P125

def adjacent (p q : Nat × Nat) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

instance (p q : Nat × Nat) : Decidable (adjacent p q) := by
  unfold adjacent
  infer_instance

def isValidPath (grid : List (List Nat)) (k : Nat) (path : List Nat) : Prop :=
  path.length = k ∧
  ∃ positions : List (Nat × Nat),
    positions.length = k ∧
    (∀ t, t < k →
      let p := positions.get! t
      p.1 < grid.length ∧ p.2 < grid.length ∧
      path.get! t = (grid.get! p.1).get! p.2) ∧
    ∀ t, t + 1 < k → adjacent (positions.get! t) (positions.get! (t + 1))

def lexicographicallyLess (k : Nat) (a b : List Nat) : Prop :=
  a.length = k ∧ b.length = k ∧
  ∃ i, i < k ∧ a.get! i < b.get! i ∧ ∀ j, j < i → a.get! j = b.get! j

namespace Spec

-- Ground-truth specification

def precondition
    (grid : List (List Nat))
    (k : Nat) : Prop :=
  let n := grid.length
  2 ≤ n ∧
  0 < k ∧
  (∀ i, i < n → (grid.get! i).length = n) ∧
  (∀ i j, i < n → j < n →
    1 ≤ (grid.get! i).get! j ∧ (grid.get! i).get! j ≤ n * n) ∧
  (∀ v, 1 ≤ v → v ≤ n * n →
    ∃! p : Nat × Nat,
      p.1 < n ∧ p.2 < n ∧ (grid.get! p.1).get! p.2 = v)

def postcondition
    (grid : List (List Nat))
    (k : Nat)
    (h_pre : precondition grid k)
    (implementation :
      (grid : List (List Nat)) →
      (k : Nat) →
      (h_pre : precondition grid k) →
      List Nat)
    (result : List Nat) : Prop :=
  isValidPath grid k result ∧
  ∀ path, isValidPath grid k path →
    path = result ∨ lexicographicallyLess k result path

def problem_spec
    (implementation : List (List Nat) → Nat → List Nat)
    (grid : List (List Nat))
    (k : Nat) : Prop :=
  ∀ h_pre : precondition grid k,
    postcondition grid k h_pre
      (fun grid k _ => implementation grid k)
      (implementation grid k)

end Spec

namespace Impl

-- Ground-truth implementation
abbrev Positions (grid : List (List Nat)) (k : Nat) :=
  Fin k → Fin grid.length × Fin grid.length

def point {grid : List (List Nat)} {k : Nat} (f : Positions grid k) (i : Fin k) : Nat × Nat :=
  ((f i).1.val, (f i).2.val)

def walk {grid : List (List Nat)} {k : Nat} (f : Positions grid k) : Prop :=
  ∀ i j : Fin k, j.val = i.val + 1 → adjacent (point f i) (point f j)

instance {grid : List (List Nat)} {k : Nat} (f : Positions grid k) : Decidable (walk f) := by
  unfold walk
  infer_instance

def values {grid : List (List Nat)} {k : Nat} (f : Positions grid k) : List Nat :=
  List.ofFn (fun i => (grid.get! (point f i).1).get! (point f i).2)

def paths (grid : List (List Nat)) (k : Nat) : Finset (List Nat) :=
  (Finset.univ.filter (fun f : Positions grid k => walk f)).image values

def implementation (grid : List (List Nat)) (k : Nat) : List Nat :=
  if h : (paths grid k).Nonempty then (paths grid k).min' h else []

lemma get_ofFn {α : Type} [Inhabited α] {k : Nat} (f : Fin k → α) (i : Nat) (hi : i < k) :
    (List.ofFn f).get! i = f ⟨i,hi⟩ := by
  simp only [List.get!_eq_getElem!]
  rw [getElem!_pos _ i (by simpa)]
  simp

lemma valid_values {grid : List (List Nat)} {k : Nat} (f : Positions grid k) (hf : walk f) :
    isValidPath grid k (values f) := by
  refine ⟨by simp [values], List.ofFn (point f), by simp, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [get_ofFn (point f) t ht]
    refine ⟨(f ⟨t,ht⟩).1.isLt, (f ⟨t,ht⟩).2.isLt, ?_⟩
    exact get_ofFn _ t ht
  · intro t ht
    rw [get_ofFn (point f) t (by omega), get_ofFn (point f) (t + 1) ht]
    exact hf _ _ rfl

lemma mem_paths_iff (grid : List (List Nat)) (k : Nat) (path : List Nat) :
    path ∈ paths grid k ↔ isValidPath grid k path := by
  constructor
  · intro hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
    exact valid_values f (Finset.mem_filter.mp hf).2
  · rintro ⟨hlen, positions, hpLen, hp, hadj⟩
    let f : Positions grid k := fun i =>
      (⟨(positions.get! i.val).1, (hp i.val i.isLt).1⟩,
       ⟨(positions.get! i.val).2, (hp i.val i.isLt).2.1⟩)
    have hf : walk f := by
      intro i j he
      change adjacent (positions.get! i.val) (positions.get! j.val)
      rw [he]
      exact hadj i.val (by omega)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ?_⟩
    apply List.ext_getElem
    · simp [values, hlen]
    · intro i hi hj
      have hik : i < k := by simpa [values] using hi
      have he := (hp i hik).2.2
      change _ = (grid.get! (point f ⟨i,hik⟩).1).get! (point f ⟨i,hik⟩).2 at he
      simp only [values, List.getElem_ofFn]
      rw [← he]
      simp only [List.get!_eq_getElem!]
      exact getElem!_pos path i hj

lemma paths_nonempty (grid : List (List Nat)) (k : Nat) (hn : 2 ≤ grid.length) :
    (paths grid k).Nonempty := by
  let f : Positions grid k := fun i => (⟨0,by omega⟩, ⟨i.val % 2, by omega⟩)
  have hf : walk f := by
    intro i j he
    dsimp [point, f, adjacent]
    right
    exact ⟨by omega, rfl⟩
  exact ⟨values f, Finset.mem_image.mpr ⟨f,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩⟩

lemma lex_index {a b : List Nat} (hab : a < b) (hlen : a.length = b.length) :
    ∃ i, i < a.length ∧ a.get! i < b.get! i ∧
      ∀ j, j < i → a.get! j = b.get! j := by
  change List.Lex (· < ·) a b at hab
  induction hab with
  | nil => simp at hlen
  | rel h => exact ⟨0, by simp, h, by intros; omega⟩
  | @cons x a b h ih =>
    obtain ⟨i, hi, hlt, heq⟩ := ih (by simpa using hlen)
    refine ⟨i + 1, by simpa using hi, ?_, ?_⟩
    · simpa [List.get!_eq_getElem!] using hlt
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => simpa [List.get!_eq_getElem!] using heq j (by omega)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(grid: List (List Nat))
(k: Nat)
: Spec.problem_spec Impl.implementation grid k := by
  intro h_pre
  have hn : 2 ≤ grid.length := h_pre.1
  have hne := paths_nonempty grid k hn
  unfold Spec.postcondition implementation
  rw [dif_pos hne]
  have hm := Finset.min'_mem (paths grid k) hne
  have hv := (mem_paths_iff grid k _).mp hm
  refine ⟨hv, ?_⟩
  intro path hp
  have hmem := (mem_paths_iff grid k path).mpr hp
  have hle := Finset.min'_le (paths grid k) path hmem
  by_cases he : path = (paths grid k).min' hne
  · exact Or.inl he
  · right
    have hlt : (paths grid k).min' hne < path := lt_of_le_of_ne hle (Ne.symm he)
    obtain ⟨i,hi,hval,hprefix⟩ := lex_index hlt (hv.1.trans hp.1.symm)
    exact ⟨hv.1, hp.1, i, by simpa [hv.1] using hi, hval, hprefix⟩

end Proof

end P125
