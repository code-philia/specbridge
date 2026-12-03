import CleverImports

/-
Function: def find_closest_elements(numbers: List[float]) -> Tuple[float, float]

Select two distinct positions in a list of at least two numbers so that the absolute difference
between their values is minimal. Return the two values in nondecreasing order. Equal values
at distinct positions form a pair with difference zero. Any minimizing pair is permitted.
-/

namespace P020

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Rat) : Prop :=
  2 ≤ numbers.length

def postcondition
    (numbers : List Rat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Rat) →
      (h_pre : precondition numbers) →
      (Rat × Rat))
    (result : Rat × Rat) : Prop :=
  let (smaller, larger) := result
    let abs_diff := |larger - smaller|
    smaller ≤ larger∧
    smaller ∈ numbers∧
    larger ∈ numbers∧
    (∀ x y : Rat,
      x ∈ numbers →
      y ∈ numbers →
      (x ≠ y ∨ 2 ≤ (numbers.filter (fun z => z = x)).length) →
      abs_diff ≤ |x-y|)∧
    (smaller = larger →
      2 ≤ (numbers.filter (fun z => z = smaller)).length)

def problem_spec
    (implementation : List Rat → (Rat × Rat))
    (numbers : List Rat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (numbers: List Rat): (Rat × Rat) :=
let n := numbers.length;
let sorted_numbers := numbers.mergeSort;
let min_diff := sorted_numbers[1]! - sorted_numbers[0]!;
let min_pair := (sorted_numbers[0]!, sorted_numbers[1]!);
let rec loop (i: Nat) (min_diff: Rat) (min_pair: (Rat × Rat)): (Rat × Rat) :=
  if i < n - 1 then
    let diff := sorted_numbers[i + 1]! - sorted_numbers[i]!;
    if diff < min_diff then
      loop (i + 1) diff (sorted_numbers[i]!, sorted_numbers[i + 1]!)
    else
      loop (i + 1) min_diff min_pair
  else
    min_pair;
loop 1 min_diff min_pair

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: List Rat → (Rat × Rat))
-- inputs
(numbers: List Rat) :=
-- spec
let spec (result: (Rat × Rat)) :=
2 ≤ numbers.length →
(let (smaller, larger) := result;
let abs_diff := |larger - smaller|;
let occursTwice (z : Rat) := 2 ≤ (numbers.filter (fun w => w = z)).length;
smaller ≤ larger ∧
smaller ∈ numbers ∧
larger ∈ numbers ∧
(smaller = larger → occursTwice smaller) ∧
(∀ x y, x ∈ numbers → y ∈ numbers → (x ≠ y ∨ occursTwice x) → abs_diff ≤ |x - y|));
-- program termination
∃ result, implementation numbers = result ∧
spec result


private lemma sorted_mergeSort_rat (l : List Rat) :
    List.Pairwise (· ≤ ·) l.mergeSort := by
  have h := List.sorted_mergeSort (le := fun a b => decide (a ≤ b))
    (by intro a b c; simp [decide_eq_true_eq]; exact fun h1 h2 => le_trans h1 h2)
    (by intro a b; simp [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
    l
  rw [List.pairwise_iff_getElem] at h ⊢
  intro i j hi hj hij
  have := h i j hi hj hij
  simp [decide_eq_true_eq] at this
  exact this

private lemma sorted_getElem_le (s : List Rat) (hs : List.Pairwise (· ≤ ·) s)
    (i j : Nat) (hi : i < s.length) (hj : j < s.length) (hij : i < j) :
    s[i] ≤ s[j] := (List.pairwise_iff_getElem.mp hs) i j hi hj hij

private lemma sorted_consec_le (s : List Rat) (hs : List.Pairwise (· ≤ ·) s)
    (j : Nat) (hj : j < s.length) (hj1 : j + 1 < s.length) :
    s[j] ≤ s[j+1] := sorted_getElem_le s hs j (j+1) hj hj1 (Nat.lt_succ_self j)

private lemma sorted_consec_diff_le (s : List Rat) (hs : List.Pairwise (· ≤ ·) s)
    (j k : Nat) (hj : j < s.length) (hj1 : j + 1 < s.length) (hk : k < s.length) (hjk : j < k) :
    s[j+1] - s[j] ≤ s[k] - s[j] := by
  have h1 : s[j] ≤ s[j+1] := sorted_consec_le s hs j hj hj1
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with h | h
  · have : s[j+1] = s[k] := by congr 1
    linarith
  · have h2 : s[j+1] ≤ s[k] := sorted_getElem_le s hs (j+1) k hj1 hk h
    linarith

private lemma loop_invariant (s : List Rat) (n : Nat) (hn : n = s.length) (hn2 : 2 ≤ n)
    (hs : List.Pairwise (· ≤ ·) s)
    (i : Nat) (hi : 1 ≤ i) (hi_bound : i + 1 ≤ n)
    (min_diff : Rat) (min_pair : Rat × Rat)
    (j : Nat) (hj : j < s.length) (hj1 : j + 1 < s.length)
    (hpair : min_pair = (s[j], s[j+1]))
    (hdiff : min_diff = s[j+1] - s[j])
    (hmin_so_far : ∀ k : Nat, k < i → ∀ (hk : k < s.length) (hk1 : k + 1 < s.length),
      min_diff ≤ s[k+1] - s[k]) :
    ∃ m : Nat, ∃ (hm : m < s.length) (hm1 : m + 1 < s.length),
      Impl.implementation.loop n s i min_diff min_pair = (s[m], s[m+1]) ∧
      (∀ k : Nat, ∀ (hk : k < s.length) (hk1 : k + 1 < s.length),
        s[m+1] - s[m] ≤ s[k+1] - s[k]) := by
  induction h_ind : n - i using Nat.rec generalizing i min_diff min_pair j with
  | zero => exfalso; simp at h_ind; omega
  | succ d ih =>
    rw [Impl.implementation.loop.eq_def]
    by_cases h_cond : i < n - 1
    · rw [if_pos h_cond]
      have hi_lt_s : i < s.length := by omega
      have hi1_lt_s : i + 1 < s.length := by omega
      have heq_i : s[i]! = s[i] := getElem!_pos s i hi_lt_s
      have heq_i1 : s[i+1]! = s[i+1] := getElem!_pos s (i+1) hi1_lt_s
      rw [heq_i, heq_i1]
      have hd_eq : n - (i + 1) = d := by omega
      have hi1_bound : (i + 1) + 1 ≤ n := by omega
      by_cases h_diff : s[i+1] - s[i] < min_diff
      · rw [if_pos h_diff]
        apply ih (i+1) (by omega) hi1_bound _ _ i hi_lt_s hi1_lt_s rfl rfl
        · intro k hk hk1 hk2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hki | hki
          · have := hmin_so_far k hki hk1 hk2; linarith
          · simp only [show k = i from hki]; linarith [le_refl (s[i+1] - s[i])]
        · exact hd_eq
      · rw [if_neg h_diff]
        apply ih (i+1) (by omega) hi1_bound _ _ j hj hj1 hpair hdiff
        · intro k hk hk1 hk2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hki | hki
          · exact hmin_so_far k hki hk1 hk2
          · simp only [show k = i from hki]; linarith [not_lt.mp h_diff]
        · exact hd_eq
    · rw [if_neg h_cond]
      refine ⟨j, hj, hj1, hpair, ?_⟩
      intro k hk hk1
      have hk_lt_i : k < i := by omega
      have := hmin_so_far k hk_lt_i hk hk1
      linarith [hdiff.symm ▸ this]

private lemma sorted_eq_consec_twice (s : List Rat) (m : Nat) (hm : m < s.length) (hm1 : m + 1 < s.length)
    (heq : s[m] = s[m+1]) :
    2 ≤ (s.filter (fun w => w = s[m])).length := by
  set x := s[m] with hx_def
  suffices h : 2 ≤ s.count x by
    have hconv : s.count x = (s.filter (fun w => w = x)).length := by
      rw [List.count_eq_length_filter]; rfl
    omega
  have hcount : s.count x = (s.take (m+1)).count x + (s.drop (m+1)).count x := by
    nth_rw 1 [← List.take_append_drop (m+1) s]
    exact List.count_append
  rw [hcount]
  have h1 : 1 ≤ (s.take (m+1)).count x := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, List.count_pos_iff]
    have hlen : m < (s.take (m+1)).length := by rw [List.length_take]; omega
    have heq2 : (s.take (m+1))[m]'hlen = x := by rw [List.getElem_take]
    rw [← heq2]; exact List.getElem_mem hlen
  have h2 : 1 ≤ (s.drop (m+1)).count x := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, List.count_pos_iff]
    have hlen : 0 < (s.drop (m+1)).length := by rw [List.length_drop]; omega
    have heq2 : (s.drop (m+1))[0]'hlen = x := by
      rw [List.getElem_drop]; simp; rw [← heq, hx_def]
    rw [← heq2]; exact List.getElem_mem hlen
  omega

private lemma perm_filter_length (l1 l2 : List Rat) (h : l1.Perm l2) (z : Rat) :
    (l1.filter (fun w => w = z)).length = (l2.filter (fun w => w = z)).length :=
  List.Perm.length_eq (h.filter _)

private lemma sorted_eq_between (s : List Rat) (hs : List.Pairwise (· ≤ ·) s)
    (i j : Nat) (hi : i < s.length) (hj : j < s.length) (hij : i < j)
    (hxi : s[i] = s[j]) :
    s[i+1]'(by omega) = s[i] := by
  have hi1 : i + 1 < s.length := by omega
  have h1 : s[i] ≤ s[i+1]'hi1 := sorted_getElem_le s hs i (i+1) hi hi1 (Nat.lt_succ_self i)
  have h2 : s[i+1]'hi1 ≤ s[j] := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h | h
    · have : s[i+1]'hi1 = s[j] := by congr 1
      linarith [this.symm.le]
    · exact sorted_getElem_le s hs (i+1) j hi1 hj h
  linarith [hxi.symm]

private lemma count_ge_two_indices (l : List Rat) (x : Rat) (h : 2 ≤ l.count x) :
    ∃ i j : Nat, ∃ (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = x ∧ l[j] = x := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp [List.count_cons] at h
    by_cases hax : a = x
    · simp only [hax, ite_true] at h
      by_cases h2 : 1 ≤ rest.count x
      · have hx_mem : x ∈ rest := by rw [← List.count_pos_iff]; omega
        obtain ⟨j', hj', hxj'⟩ := List.getElem_of_mem hx_mem
        refine ⟨0, j'+1, by simp, by simp; omega, by omega, ?_, ?_⟩
        · simp [hax]
        · simp [hxj']
      · push_neg at h2; simp [Nat.lt_one_iff] at h2; omega
    · simp only [hax, ite_false] at h
      obtain ⟨i', j', hi', hj', hij', hxi', hxj'⟩ := ih h
      refine ⟨i'+1, j'+1, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
      · simp [hxi']
      · simp [hxj']

private lemma sorted_twice_consec (s : List Rat) (hs : List.Pairwise (· ≤ ·) s) (x : Rat)
    (h : 2 ≤ (s.filter (fun w => w = x)).length) :
    ∃ j : Nat, ∃ (hj : j < s.length) (hj1 : j + 1 < s.length),
      s[j] = x ∧ s[j+1] = x := by
  have hcount : 2 ≤ s.count x := by
    have : s.count x = (s.filter (fun w => w = x)).length := by
      rw [List.count_eq_length_filter]; rfl
    omega
  obtain ⟨i, j, hi, hj, hij, hxi, hxj⟩ := count_ge_two_indices s x hcount
  have hi1 : i + 1 < s.length := by omega
  have heq : s[i+1]'hi1 = s[i] := sorted_eq_between s hs i j hi hj hij (by rw [hxi, hxj])
  exact ⟨i, hi, hi1, hxi, by rw [heq, hxi]⟩

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(numbers: List Rat)
: reference_spec Impl.implementation numbers :=
by
  unfold reference_spec Impl.implementation
  refine ⟨_, rfl, ?_⟩
  intro h_len
  simp only []
  set s := numbers.mergeSort with hs_def
  set n := numbers.length with hn_def
  have hn2 : 2 ≤ n := h_len
  have hs_sorted : List.Pairwise (· ≤ ·) s := sorted_mergeSort_rat numbers
  have hs_len : s.length = n := List.length_mergeSort numbers
  have hs_perm : s.Perm numbers := List.mergeSort_perm numbers _
  have h0_lt : 0 < s.length := by omega
  have h1_lt : 1 < s.length := by omega
  obtain ⟨m, hm, hm1, hloop_eq, hloop_min⟩ := loop_invariant s n hs_len.symm hn2 hs_sorted
    1 (by omega) (by omega)
    (s[1]! - s[0]!) (s[0]!, s[1]!)
    0 h0_lt h1_lt
    (by rw [getElem!_pos s 0 h0_lt, getElem!_pos s 1 h1_lt])
    (by rw [getElem!_pos s 1 h1_lt, getElem!_pos s 0 h0_lt])
    (by intro k hk hk1 hk2
        have hk0 : k = 0 := by omega
        subst hk0
        rw [getElem!_pos s 0 h0_lt, getElem!_pos s 1 h1_lt])
  rw [hloop_eq]
  have hm_le : s[m] ≤ s[m+1] := sorted_consec_le s hs_sorted m hm hm1
  refine ⟨hm_le, ?_, ?_, ?_, ?_⟩
  · exact hs_perm.mem_iff.mp (List.getElem_mem hm)
  · exact hs_perm.mem_iff.mp (List.getElem_mem hm1)
  · intro heq
    have h_twice_s : 2 ≤ (s.filter (fun w => w = s[m])).length :=
      sorted_eq_consec_twice s m hm hm1 heq
    rw [← perm_filter_length s numbers hs_perm]
    exact h_twice_s
  · intro x y hx hy hxy_cond
    have habs_diff : |s[m+1] - s[m]| = s[m+1] - s[m] := abs_of_nonneg (by linarith)
    rw [habs_diff]
    have hx_s : x ∈ s := hs_perm.mem_iff.mpr hx
    have hy_s : y ∈ s := hs_perm.mem_iff.mpr hy
    obtain ⟨ix, hix, hxi⟩ := List.getElem_of_mem hx_s
    obtain ⟨iy, hiy, hyi⟩ := List.getElem_of_mem hy_s
    rcases hxy_cond with hne | hocc
    · have hne_s : s[ix] ≠ s[iy] := by rw [hxi, hyi]; exact hne
      rw [← hxi, ← hyi]
      rcases le_or_gt (s[ix]) (s[iy]) with hle | hlt
      · rw [abs_of_nonpos (by linarith)]
        have hixiy : ix ≠ iy := fun h => by simp [h] at hne_s
        rcases Nat.lt_or_gt_of_ne hixiy with h | h
        · have hconsec := sorted_consec_diff_le s hs_sorted ix iy hix (by omega) hiy h
          have hmin := hloop_min ix hix (by omega)
          linarith
        · have := sorted_getElem_le s hs_sorted iy ix hiy hix h
          exact absurd (le_antisymm hle this) hne_s
      · rw [abs_of_nonneg (by linarith)]
        have hiyix : iy < ix := by
          rcases Nat.lt_or_ge iy ix with h | h
          · exact h
          · rcases Nat.eq_or_lt_of_le h with h | h
            · simp [h] at hlt
            · have := sorted_getElem_le s hs_sorted ix iy hix hiy h
              linarith
        have hconsec := sorted_consec_diff_le s hs_sorted iy ix hiy (by omega) hix hiyix
        have hmin := hloop_min iy hiy (by omega)
        linarith
    · have h_twice_s : 2 ≤ (s.filter (fun w => w = s[ix])).length := by
        rw [perm_filter_length s numbers hs_perm]
        rw [hxi]
        exact hocc
      obtain ⟨j, hj, hj1, hjx, hjx1⟩ := sorted_twice_consec s hs_sorted (s[ix]) h_twice_s
      have hzero : s[j+1]'hj1 - s[j]'hj = 0 := by rw [hjx1, hjx]; ring
      have hmin := hloop_min j hj hj1
      have hge : 0 ≤ s[m+1] - s[m] := by linarith
      have heq : s[m+1] - s[m] = 0 := by linarith [hzero ▸ hmin]
      rw [heq]
      exact abs_nonneg _




-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Rat)
: Spec.problem_spec Impl.implementation numbers
:=
by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness numbers
  obtain ⟨hsort, hleft, hright, htwice, hmin⟩ := hspec h_pre
  change Impl.implementation numbers = result at heq
  change Spec.postcondition numbers h_pre _ (Impl.implementation numbers)
  rw [heq]
  exact ⟨hsort, hleft, hright, hmin, htwice⟩

end Proof

end P020
