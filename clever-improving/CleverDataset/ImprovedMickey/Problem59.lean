import CleverImports

/-
Function: def largest_prime_factor(n: Nat) -> Nat

Return the largest prime factor of n. Assume n > 1 and is not a prime.

Public examples
largest_prime_factor(13195) → 29
largest_prime_factor(2048) → 2
-/

namespace P059

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- input condition
  1 < n ∧ ¬ Nat.Prime n
  -- spec

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- input condition
  Nat.Prime result ∧
    result ∣ n ∧
    ∀ i, i < n ∧ i ∣ n ∧ Nat.Prime i → i ≤ result

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n: Nat) : Nat :=
  ((List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n)).foldl Nat.max 0

end Impl

namespace Proof

private lemma le_foldl_max (l : List Nat) (x : Nat) (h : x ∈ l) :
    x ≤ l.foldl Nat.max 0 := by
  have key : ∀ (acc : Nat) (l : List Nat), acc ≤ l.foldl Nat.max acc := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih =>
        simp [List.foldl]
        exact le_trans (Nat.le_max_left acc hd) (ih (Nat.max acc hd))
  have key2 : ∀ (acc : Nat) (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldl Nat.max acc := by
    intro acc l x hx
    induction l generalizing acc with
    | nil => exact absurd hx List.not_mem_nil
    | cons hd tl ih =>
        simp [List.foldl]
        rw [List.mem_cons] at hx
        cases hx with
        | inl h =>
            subst h
            exact le_trans (Nat.le_max_right acc x) (key (Nat.max acc x) tl)
        | inr h => exact ih (Nat.max acc hd) h
  exact key2 0 l x h

private lemma foldl_max_mem (l : List Nat) (h : l ≠ []) :
    l.foldl Nat.max 0 ∈ l := by
  have hmax : ∃ m, l.max? = some m := by
    cases l with
    | nil => exact absurd rfl h
    | cons hd tl => exact ⟨_, List.max?_cons⟩
  obtain ⟨m, hm⟩ := hmax
  have hmem : m ∈ l := (List.max?_eq_some_iff.mp hm).1
  have hmax_val : m = l.foldl Nat.max 0 := by
    rw [List.foldl_max]
    simp [hm]
  rw [← hmax_val]
  exact hmem

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  set result := ((List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n)).foldl Nat.max 0
  have hpf : ∃ p, Nat.Prime p ∧ p ∣ n := by
    exact ⟨n.minFac, Nat.minFac_prime (Nat.ne_of_gt h_pre.1), Nat.minFac_dvd n⟩
  have hlist_nonempty : ((List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n)) ≠ [] := by
    intro h
    obtain ⟨p, hp, hpn⟩ := hpf
    have hn_pos : 0 < n := Nat.lt_trans Nat.zero_lt_one h_pre.1
    have hp_lt : p < n + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hn_pos hpn)
    have hp_filter : p ∈ (List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n) := by
      simp [List.mem_filter, List.mem_range, hp, hpn, hp_lt]
    rw [h] at hp_filter
    exact absurd hp_filter List.not_mem_nil
  have hresult_mem : result ∈ ((List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n)) := by
    exact foldl_max_mem _ hlist_nonempty
  have hresult_filter : Nat.Prime result ∧ result ∣ n := by
    simp [List.mem_filter] at hresult_mem
    exact hresult_mem.2
  refine ⟨hresult_filter.1, hresult_filter.2, ?_⟩
  intro i ⟨hi_lt, hi_dvd, hi_prime⟩
  have hi_mem : i ∈ ((List.range (n + 1)).filter (fun i => Nat.Prime i ∧ i ∣ n)) := by
    simp [List.mem_filter, List.mem_range, hi_prime, hi_dvd]
    linarith
  exact le_foldl_max _ i hi_mem

end Proof

end P059
