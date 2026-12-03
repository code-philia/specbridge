import CleverImports

/-
Function: def largest_divisor(n: int) -> int

Given an integer n greater than 1, return its largest positive divisor
strictly smaller than n.

Public examples
largest_divisor(15) → 5
-/

namespace P024

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  1 < n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  0 < result ∧
    result ∣ n ∧
    result < n ∧
    ∀ x : Nat,
      x ∣ n →
      x < n →
      x ≤ result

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
let possible_divisors := (List.range (n / 2 + 1)).drop 1
let reversed_possible_divisors := List.reverse possible_divisors;
Id.run do
  for i in reversed_possible_divisors do
    if n % i = 0 then
      return i
  return 1

end Impl

namespace Proof

private def reference_spec
-- function signature
(implementation: Nat → Nat)
-- inputs
(n: Nat) :=
-- spec
let spec (result: Nat) :=
if 1 < n then
  0 < result ∧ result < n ∧ result ∣ n ∧
  ∀ x, x ∣ n → x < n → x ≤ result
else
  result = 1;
-- program termination
∃ result, implementation n = result ∧
spec result


-- Helper: find first divisor in list
def findFirstDivOpt (n : Nat) : List Nat → Option Nat
  | [] => none
  | i :: rest => if n % i = 0 then some i else findFirstDivOpt n rest

-- Key lemma: the forIn loop computes findFirstDivOpt
private lemma forIn_simp_body_eq_mprod (n : Nat) (l : List Nat) :
    MProd.fst (forIn l (MProd.mk (none : Option Nat) PUnit.unit) (fun i (r : MProd (Option Nat) PUnit) =>
      (ite (n % i = 0)
        (ForInStep.done (MProd.mk (some i) PUnit.unit) : Id (ForInStep (MProd (Option Nat) PUnit)))
        (ForInStep.yield (MProd.mk (none : Option Nat) PUnit.unit)))) : Id _) =
    findFirstDivOpt n l := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    rw [List.forIn_cons]
    simp only [findFirstDivOpt]
    split_ifs with h
    · rfl
    · exact ih

private lemma match_eq_getD (o : Option Nat) :
    (match o with | none => 1 | some a => a) = o.getD 1 := by
  cases o <;> rfl

-- Impl.implementation = findFirstDivOpt result or 1
private lemma impl_eq_findFirstDivOpt (n : Nat) :
    Impl.implementation n = (findFirstDivOpt n (List.reverse ((List.range (n / 2 + 1)).drop 1))).getD 1 := by
  simp only [Impl.implementation, Id.run, bind, Id.instMonad]
  rw [← match_eq_getD]
  congr 1
  exact forIn_simp_body_eq_mprod n _

private lemma findFirstDivOpt_some_mem (n : Nat) (l : List Nat) (v : Nat)
    (h : findFirstDivOpt n l = some v) : v ∈ l ∧ n % v = 0 := by
  induction l with
  | nil => simp [findFirstDivOpt] at h
  | cons i rest ih =>
    simp only [findFirstDivOpt] at h
    split_ifs at h with hmod
    · injection h with h'
      subst h'
      exact ⟨List.mem_cons_self, hmod⟩
    · have ⟨hmem, hdvd⟩ := ih h
      exact ⟨List.mem_cons_of_mem i hmem, hdvd⟩

private lemma findFirstDivOpt_none_iff (n : Nat) (l : List Nat) :
    findFirstDivOpt n l = none ↔ ∀ i ∈ l, n % i ≠ 0 := by
  induction l with
  | nil => simp [findFirstDivOpt]
  | cons i rest ih =>
    simp only [findFirstDivOpt]
    split_ifs with h
    · simp [h]
    · simp only [List.mem_cons]
      rw [ih]
      constructor
      · intro hall j hj
        cases hj with
        | inl h' => subst h'; exact h
        | inr h' => exact hall j h'
      · intro hall j hj
        exact hall j (Or.inr hj)

private lemma findFirstDivOpt_max_of_sorted (n : Nat) (l : List Nat)
    (hsorted : List.Sorted (· ≥ ·) l)
    (v : Nat) (hv : findFirstDivOpt n l = some v) :
    ∀ x ∈ l, n % x = 0 → x ≤ v := by
  induction l with
  | nil => simp [findFirstDivOpt] at hv
  | cons i rest ih =>
    simp only [findFirstDivOpt] at hv
    split_ifs at hv with h
    · injection hv with hv'
      subst hv'
      intro x hx hxmod
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h' => subst h'; exact Nat.le_refl _
      | inr h' =>
        have hsorted' := List.sorted_cons.mp hsorted
        have := hsorted'.1 x h'
        omega
    · have hsorted' := (List.sorted_cons.mp hsorted).2
      have ih' := ih hsorted' hv
      intro x hx hxmod
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h' => subst h'; exact absurd hxmod h
      | inr h' => exact ih' x h' hxmod

private lemma list_sorted_ge (n : Nat) :
    List.Sorted (· ≥ ·) (List.reverse (List.drop 1 (List.range (n / 2 + 1)))) := by
  unfold List.Sorted
  rw [List.pairwise_reverse]
  change List.Sorted (· ≤ ·) (List.drop 1 (List.range (n / 2 + 1)))
  unfold List.Sorted
  apply List.Pairwise.sublist (List.drop_sublist 1 _)
  exact List.sorted_le_range _

private lemma mem_list_iff (n i : Nat) :
    i ∈ List.reverse (List.drop 1 (List.range (n / 2 + 1))) ↔ 1 ≤ i ∧ i ≤ n / 2 := by
  rw [List.mem_reverse]
  rw [List.mem_iff_getElem]
  constructor
  · intro ⟨j, hj, hjval⟩
    simp at hjval
    subst hjval
    simp at hj
    omega
  · intro ⟨hi1, hi2⟩
    use i - 1
    refine ⟨?_, ?_⟩
    · simp; omega
    · simp; omega

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(n: Nat)
: reference_spec Impl.implementation n
:= by
  unfold reference_spec
  use Impl.implementation n
  constructor
  · rfl
  · simp only
    split_ifs with hn
    · rw [impl_eq_findFirstDivOpt]
      have h1_mem : 1 ∈ List.reverse (List.drop 1 (List.range (n / 2 + 1))) := by
        rw [mem_list_iff]; omega
      have h1_mod : n % 1 = 0 := Nat.mod_one n
      have hsome : ∃ v, findFirstDivOpt n (List.reverse (List.drop 1 (List.range (n / 2 + 1)))) = some v := by
        apply Option.ne_none_iff_exists'.mp
        intro h
        rw [findFirstDivOpt_none_iff] at h
        exact absurd h1_mod (h 1 h1_mem)
      obtain ⟨v, hv⟩ := hsome
      rw [hv]
      simp [Option.getD]
      obtain ⟨hmem, hmod⟩ := findFirstDivOpt_some_mem n _ v hv
      rw [mem_list_iff] at hmem
      refine ⟨?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · exact Nat.dvd_of_mod_eq_zero hmod
      · intro x hxdvd hxlt
        have hxpos : 0 < x := by
          cases x with
          | zero => simp at hxdvd; omega
          | succ x => omega
        have hx_le_half : x ≤ n / 2 := by
          by_contra h
          push_neg at h
          have hn_div_x_ge1 : 1 ≤ n / x := by
            rw [Nat.le_div_iff_mul_le hxpos]
            simp
            exact Nat.le_of_dvd (by omega) hxdvd
          have hn_div_x_lt2 : n / x < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < x)]
            omega
          have hn_div_x_eq1 : n / x = 1 := by omega
          have := Nat.div_mul_cancel hxdvd
          rw [hn_div_x_eq1] at this
          simp at this
          omega
        have hx_mem : x ∈ List.reverse (List.drop 1 (List.range (n / 2 + 1))) := by
          rw [mem_list_iff]; exact ⟨by omega, hx_le_half⟩
        have hxmod : n % x = 0 := Nat.mod_eq_zero_of_dvd hxdvd
        exact findFirstDivOpt_max_of_sorted n _ (list_sorted_ge n) v hv x hx_mem hxmod
    · rw [impl_eq_findFirstDivOpt]
      have hn : n ≤ 1 := by omega
      have hempty : List.reverse (List.drop 1 (List.range (n / 2 + 1))) = [] := by
        simp [List.reverse_eq_nil_iff]
        omega
      rw [hempty]
      simp [findFirstDivOpt, Option.getD]



-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness n
  have hn : 1 < n := h_pre
  simp only [if_pos hn] at hspec
  obtain ⟨hpos, hlt, hdvd, hmax⟩ := hspec
  change Impl.implementation n = result at heq
  change Spec.postcondition n h_pre _ (Impl.implementation n)
  rw [heq]
  exact ⟨hpos, hdvd, hlt, hmax⟩

end Proof

end P024
