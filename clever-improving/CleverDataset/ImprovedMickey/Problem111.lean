import CleverImports

/-
Function: def histogram(s : str) -> Dict[str, int]

Given one or more lowercase English letters separated by single spaces,
return a map from the most frequent letter to its count. If several
letters tie for the highest frequency, include all of them.
-/

namespace P111

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  let chars := s.splitOn " "
  chars.all (fun c => c.length = 1) ∧
    s.all (fun c => c.isLower ∨ c = ' ')

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      Std.HashMap Char Nat)
    (result : Std.HashMap Char Nat) : Prop :=
  (∀ key ∈ result.keys,
    key.isLower ∧
      key ∈ s.data ∧
      result.get! key = s.count key) ∧
  (∀ char ∈ s.data, char.isLower →
    ((∃ char2 ∈ s.data,
        char2.isLower ∧ char2 ≠ char ∧ s.count char < s.count char2) ↔
      char ∉ result.keys))

def problem_spec
    (implementation : String → Std.HashMap Char Nat)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s: String) : Std.HashMap Char Nat :=
let letters := s.data.filter (fun c => c.isLower)
let maxCount := letters.foldl (fun currentMax c => Nat.max currentMax (s.count c)) 0
letters.foldl
  (fun result c =>
    if s.count c = maxCount then
      result.insert c (s.count c)
    else
      result)
  (Std.HashMap.emptyWithCapacity : Std.HashMap Char Nat)

-- Helper lemmas for the proof
private lemma get!_insert_ne_char (m : Std.HashMap Char Nat) (k h : Char) (v : Nat) (hne : h ≠ k) :
    (m.insert h v).get! k = m.get! k := by
  simp only [Std.HashMap.get!, Std.HashMap.insert]
  rw [Std.DHashMap.Const.get!_insert]
  simp [show (h == k) = false from by simp [hne]]

private lemma get!_foldl_not_reinserted (l : List Char) (p : Char → Prop) [DecidablePred p] (v : Char → Nat)
    (m : Std.HashMap Char Nat) (k : Char)
    (hm : m.get! k = v k)
    (hnot : ∀ c ∈ l, p c → c ≠ k) :
    (l.foldl (fun acc c => if p c then acc.insert c (v c) else acc) m).get! k = v k := by
  induction l generalizing m with
  | nil => simpa
  | cons h t ih =>
    simp only [List.foldl]
    split_ifs with hph
    · apply ih (m.insert h (v h))
      · rw [get!_insert_ne_char _ _ _ _ (hnot h List.mem_cons_self hph)]; exact hm
      · intro c hct hpc; exact hnot c (List.mem_cons_of_mem h hct) hpc
    · apply ih m hm
      intro c hct hpc; exact hnot c (List.mem_cons_of_mem h hct) hpc

private lemma get!_foldl_inserted (l : List Char) (p : Char → Prop) [DecidablePred p] (v : Char → Nat)
    (m : Std.HashMap Char Nat) (k : Char)
    (hk : ∃ c ∈ l, p c ∧ c = k)
    (hconsistent : ∀ c ∈ l, p c → c = k → v c = v k) :
    (l.foldl (fun acc c => if p c then acc.insert c (v c) else acc) m).get! k = v k := by
  induction l generalizing m with
  | nil => simp at hk
  | cons h t ih =>
    simp only [List.foldl]
    split_ifs with hph
    · rcases hk with ⟨c, hc, hpc, hck⟩
      rcases List.mem_cons.mp hc with (rfl | hct)
      · by_cases ht : ∃ c2 ∈ t, p c2 ∧ c2 = k
        · apply ih (m.insert c (v c)) ht
          intro c2 hc2t hpc2 hck2
          exact hconsistent c2 (List.mem_cons_of_mem c hc2t) hpc2 hck2
        · apply get!_foldl_not_reinserted
          · subst hck; simp
          · intro c2 hc2t hpc2 hne
            exact ht ⟨c2, hc2t, hpc2, hne⟩
      · apply ih (m.insert h (v h)) ⟨c, hct, hpc, hck⟩
        intro c2 hc2t hpc2 hck2
        exact hconsistent c2 (List.mem_cons_of_mem h hc2t) hpc2 hck2
    · rcases hk with ⟨c, hc, hpc, hck⟩
      rcases List.mem_cons.mp hc with (rfl | hct)
      · exact absurd hpc hph
      · apply ih m ⟨c, hct, hpc, hck⟩
        intro c2 hc2t hpc2 hck2
        exact hconsistent c2 (List.mem_cons_of_mem h hc2t) hpc2 hck2

private lemma mem_foldl_insert_iff (l : List Char) (p : Char → Prop) [DecidablePred p] (v : Char → Nat)
    (m : Std.HashMap Char Nat) (k : Char) :
    k ∈ (l.foldl (fun acc c => if p c then acc.insert c (v c) else acc) m) ↔
    k ∈ m ∨ (∃ c ∈ l, p c ∧ c = k) := by
  induction l generalizing m with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl]
    split_ifs with hph
    · rw [ih, Std.HashMap.mem_insert]
      constructor
      · rintro (hm | ⟨c, hc, hpc, hck⟩)
        · rcases hm with (hhk | hm)
          · right; exact ⟨h, List.mem_cons_self, hph, eq_of_beq hhk⟩
          · left; exact hm
        · right; exact ⟨c, List.mem_cons_of_mem h hc, hpc, hck⟩
      · rintro (hm | ⟨c, hc, hpc, hck⟩)
        · left; right; exact hm
        · rcases List.mem_cons.mp hc with (rfl | hct)
          · left; left; simp [hck]
          · right; exact ⟨c, hct, hpc, hck⟩
    · rw [ih]
      constructor
      · rintro (hm | ⟨c, hc, hpc, hck⟩)
        · left; exact hm
        · right; exact ⟨c, List.mem_cons_of_mem h hc, hpc, hck⟩
      · rintro (hm | ⟨c, hc, hpc, hck⟩)
        · left; exact hm
        · rcases List.mem_cons.mp hc with (rfl | hct)
          · exfalso; exact hph hpc
          · right; exact ⟨c, hct, hpc, hck⟩

private lemma foldl_max_ge_init (l : List Char) (f : Char → Nat) (init : Nat) :
    init ≤ l.foldl (fun m c => Nat.max m (f c)) init := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl]
    exact le_trans (Nat.le_max_left _ _) (ih _)

private lemma foldl_max_ge (l : List Char) (f : Char → Nat) (init : Nat) :
    ∀ c ∈ l, f c ≤ l.foldl (fun m c => Nat.max m (f c)) init := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    intro c hc
    simp only [List.foldl]
    rcases List.mem_cons.mp hc with (rfl | hct)
    · apply le_trans (Nat.le_max_right _ _)
      exact foldl_max_ge_init t f _
    · exact ih _ c hct

private lemma foldl_max_achieved (l : List Char) (f : Char → Nat) (init : Nat) :
    let m := l.foldl (fun acc c => Nat.max acc (f c)) init
    m = init ∨ ∃ c ∈ l, f c = m := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl]
    rcases ih (Nat.max init (f h)) with (hm | ⟨c, hc, hfc⟩)
    · rw [hm]
      rcases le_or_gt init (f h) with (h1 | h1)
      · right; exact ⟨h, List.mem_cons_self, by simp [Nat.max_eq_right h1]⟩
      · left; simp [Nat.max_eq_left (Nat.le_of_lt h1)]
    · right; exact ⟨c, List.mem_cons_of_mem h hc, hfc⟩

private theorem histogram_properties (s : String) :
    (∀ key ∈ (implementation s).keys, (implementation s).get! key = s.count key) ∧
    (∀ char, char ∈ (implementation s).keys ↔
      char ∈ s.data ∧ char.isLower ∧
      ∀ char2 ∈ s.data, char2.isLower → s.count char2 ≤ s.count char) := by
  unfold implementation
  set letters := s.data.filter (fun c => c.isLower) with hletters_def
  set maxCount := letters.foldl (fun currentMax c => Nat.max currentMax (s.count c)) 0 with hmaxCount_def
  set result := letters.foldl
    (fun r c => if s.count c = maxCount then r.insert c (s.count c) else r)
    (Std.HashMap.emptyWithCapacity : Std.HashMap Char Nat) with hresult_def
  -- Key fact: k ∈ result ↔ k ∈ letters ∧ s.count k = maxCount
  have hmem : ∀ k : Char, k ∈ result ↔ k ∈ letters ∧ s.count k = maxCount := by
    intro k
    rw [hresult_def, mem_foldl_insert_iff letters (fun c => s.count c = maxCount) (s.count ·)]
    constructor
    · rintro (hm | ⟨c, hc, hpc, hck⟩)
      · exact absurd hm Std.HashMap.not_mem_emptyWithCapacity
      · subst hck; exact ⟨hc, hpc⟩
    · rintro ⟨hk, hpk⟩
      right; exact ⟨k, hk, hpk, rfl⟩
  constructor
  · -- Part 1: ∀ key ∈ result.keys, result.get! key = s.count key
    intro key hkey
    rw [Std.HashMap.mem_keys] at hkey
    have ⟨hkey_letters, hkey_max⟩ := (hmem key).mp hkey
    rw [hresult_def]
    apply get!_foldl_inserted letters (fun c => s.count c = maxCount) (s.count ·)
    · exact ⟨key, hkey_letters, hkey_max, rfl⟩
    · intro c _ _ hck; subst hck; rfl
  · -- Part 2: ∀ char, char ∈ result.keys ↔ maximalLower char
    intro char
    rw [Std.HashMap.mem_keys, hmem]
    constructor
    · rintro ⟨hchar_letters, hchar_max⟩
      rw [hletters_def, List.mem_filter] at hchar_letters
      refine ⟨hchar_letters.1, hchar_letters.2, ?_⟩
      intro char2 hchar2 hchar2_lower
      have hchar2_letters : char2 ∈ letters := by
        rw [hletters_def, List.mem_filter]; exact ⟨hchar2, hchar2_lower⟩
      calc s.count char2 ≤ maxCount := foldl_max_ge letters (s.count ·) 0 char2 hchar2_letters
           _ = s.count char := hchar_max.symm
    · rintro ⟨hchar_data, hchar_lower, hchar_max⟩
      constructor
      · rw [hletters_def, List.mem_filter]; exact ⟨hchar_data, hchar_lower⟩
      · apply le_antisymm
        · apply foldl_max_ge
          rw [hletters_def, List.mem_filter]; exact ⟨hchar_data, hchar_lower⟩
        · rcases foldl_max_achieved letters (s.count ·) 0 with (hm | ⟨c, hc, hfc⟩)
          · rw [hmaxCount_def, hm]; exact Nat.zero_le _
          · rw [hmaxCount_def, ← hfc]
            apply hchar_max
            · rw [hletters_def, List.mem_filter] at hc; exact hc.1
            · rw [hletters_def, List.mem_filter] at hc; exact hc.2

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  unfold Spec.postcondition
  obtain ⟨hcount, hmem⟩ := histogram_properties s
  constructor
  · intro key hk
    have hp := (hmem key).mp hk
    exact ⟨hp.2.1, hp.1, hcount key hk⟩
  · intro char hc hl
    rw [hmem]
    constructor
    · rintro ⟨other, ho, hol, _, hgt⟩ ⟨_, _, hmax⟩
      have := hmax other ho hol
      omega
    · intro hn
      have hnot : ¬ ∀ other ∈ s.data, other.isLower → s.count other ≤ s.count char := by
        intro h; exact hn ⟨hc, hl, h⟩
      push_neg at hnot
      obtain ⟨other, ho, hol, hgt⟩ := hnot
      exact ⟨other, ho, hol, by intro he; subst other; omega, hgt⟩

end Proof

end P111
