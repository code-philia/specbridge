import CleverImports

/-
Function: def pluck(numbers: List[Int]) -> List[Int]

Given a list of nonnegative integers, select the smallest even value. If it
occurs more than once, select its first occurrence. Return a list
[smallest_value, its_zero_based_index]. If the input is empty or contains no
even value, return [].

Public examples
pluck([4, 2, 3]) → [2, 1]
pluck([1, 2, 3]) → [2, 1]
pluck([]) → []
pluck([5, 0, 3, 0, 4, 2]) → [0, 1]
-/

namespace P068

namespace Spec

-- Ground-truth specification

def precondition
    (numbers : List Nat) : Prop :=
  True

def postcondition
    (numbers : List Nat)
    (h_pre : precondition numbers)
    (implementation :
      (numbers : List Nat) →
      (h_pre : precondition numbers) →
      List Nat)
    (result : List Nat) : Prop :=
  (result.length = 0 ↔
      ∀ i, i < numbers.length → numbers[i]! % 2 = 1) ∧
    (result.length = 2 ↔
      ∃ i, i < numbers.length ∧
        numbers[i]! % 2 = 0 ∧
        result[0]! = numbers[i]! ∧
        result[1]! = i ∧
        (∀ j, j < numbers.length → j < i →
          (numbers[j]! % 2 = 1 ∨ numbers[i]! < numbers[j]!)) ∧
        (∀ k, k < numbers.length → numbers[k]! % 2 = 0 →
          numbers[i]! ≤ numbers[k]!))

def problem_spec
    (implementation : List Nat → List Nat)
    (numbers : List Nat) : Prop :=
  ∀ h_pre : precondition numbers,
    postcondition numbers h_pre
      (fun numbers _ => implementation numbers)
      (implementation numbers)

end Spec

namespace Impl

def implementationAux (idx : Nat) : List Nat → Option (Nat × Nat)
| [] => none
| x :: xs =>
  let rest := implementationAux (idx + 1) xs
  if x % 2 = 0 then
    match rest with
    | none => some (x, idx)
    | some (v, k) => if x ≤ v then some (x, idx) else some (v, k)
  else
    rest

def implementation (numbers: List Nat) : List Nat :=
match implementationAux 0 numbers with
| none => []
| some (v, i) => [v, i]

-- Helper: xs[i]?.getD 0 = xs[i]!
private lemma getD_zero_eq (xs : List Nat) (i : Nat) : xs[i]?.getD 0 = xs[i]! := by
  rw [List.getElem!_eq_getElem?_getD]; rfl

-- Helper: implementationAux returns none iff all elements are odd
private lemma implementationAux_none_iff (idx : Nat) (xs : List Nat) :
    implementationAux idx xs = none ↔ ∀ i, i < xs.length → xs[i]! % 2 = 1 := by
  induction xs generalizing idx with
  | nil => simp [implementationAux]
  | cons x xs ih =>
    constructor
    · intro haux
      unfold implementationAux at haux
      by_cases hx : x % 2 = 0
      · simp only [if_pos hx] at haux
        cases h : implementationAux (idx + 1) xs with
        | none =>
          simp only [h] at haux
          simp at haux
        | some p =>
          simp only [h] at haux
          by_cases hle : x ≤ p.1
          · simp [if_pos hle] at haux
          · simp [if_neg hle] at haux
      · simp only [if_neg hx] at haux
        intro i hi
        cases i with
        | zero => simp; omega
        | succ i =>
          have := (ih (idx + 1)).mp haux i (by simp only [List.length_cons] at hi; omega)
          simpa using this
    · intro hall
      unfold implementationAux
      have hx : x % 2 = 1 := by have := hall 0 (by simp); simpa using this
      simp only [if_neg (by omega : ¬x % 2 = 0)]
      apply (ih (idx + 1)).mpr
      intro i hi
      have := hall (i + 1) (by simp only [List.length_cons]; omega)
      simpa using this

-- Helper: if implementationAux returns some (v, k), then k >= idx
private lemma implementationAux_idx_ge (idx : Nat) (xs : List Nat) :
    ∀ v k, implementationAux idx xs = some (v, k) → k ≥ idx := by
  induction xs generalizing idx with
  | nil => simp [implementationAux]
  | cons x xs ih =>
    intro v k heq
    unfold implementationAux at heq
    by_cases hx : x % 2 = 0
    · simp only [if_pos hx] at heq
      cases h : implementationAux (idx + 1) xs with
      | none =>
        simp only [h, Option.some.injEq, Prod.mk.injEq] at heq
        omega
      | some p =>
        obtain ⟨v', k'⟩ := p
        simp only [h] at heq
        by_cases hle : x ≤ v'
        · simp only [if_pos hle, Option.some.injEq, Prod.mk.injEq] at heq
          omega
        · simp only [if_neg hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hk : k = k' := heq.2.symm
          subst hk
          -- After subst: k' is replaced by k, h : implementationAux (idx+1) xs = some (v', k)
          have := ih (idx + 1) v' k h
          omega
    · simp only [if_neg hx] at heq
      have := ih (idx + 1) v k heq
      omega

-- Helper: if implementationAux returns some (v, k), then k - idx < xs.length
private lemma implementationAux_idx_lt (idx : Nat) (xs : List Nat) :
    ∀ v k, implementationAux idx xs = some (v, k) → k - idx < xs.length := by
  induction xs generalizing idx with
  | nil => simp [implementationAux]
  | cons x xs ih =>
    intro v k heq
    unfold implementationAux at heq
    by_cases hx : x % 2 = 0
    · simp only [if_pos hx] at heq
      cases h : implementationAux (idx + 1) xs with
      | none =>
        simp only [h, Option.some.injEq, Prod.mk.injEq] at heq
        simp [heq.2.symm]
      | some p =>
        obtain ⟨v', k'⟩ := p
        simp only [h] at heq
        by_cases hle : x ≤ v'
        · simp only [if_pos hle, Option.some.injEq, Prod.mk.injEq] at heq
          simp [heq.2.symm]
        · simp only [if_neg hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hk : k = k' := heq.2.symm
          subst hk
          -- After subst: k' is replaced by k, h : implementationAux (idx+1) xs = some (v', k)
          have hlt := ih (idx + 1) v' k h
          simp only [List.length_cons]; omega
    · simp only [if_neg hx] at heq
      have hlt := ih (idx + 1) v k heq
      simp only [List.length_cons]; omega

-- Helper: if implementationAux returns some (v, k), then xs[k-idx]! = v and v is even
private lemma implementationAux_val (idx : Nat) (xs : List Nat) :
    ∀ v k, implementationAux idx xs = some (v, k) →
    k ≥ idx ∧ k - idx < xs.length ∧ xs[k - idx]! = v ∧ v % 2 = 0 := by
  induction xs generalizing idx with
  | nil => simp [implementationAux]
  | cons x xs ih =>
    intro v k heq
    unfold implementationAux at heq
    by_cases hx : x % 2 = 0
    · simp only [if_pos hx] at heq
      cases h : implementationAux (idx + 1) xs with
      | none =>
        simp only [h, Option.some.injEq, Prod.mk.injEq] at heq
        have hv : v = x := heq.1.symm
        have hk : k = idx := heq.2.symm
        subst hv; subst hk
        simp [hx]
      | some p =>
        obtain ⟨v', k'⟩ := p
        simp only [h] at heq
        by_cases hle : x ≤ v'
        · simp only [if_pos hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hv : v = x := heq.1.symm
          have hk : k = idx := heq.2.symm
          subst hv; subst hk
          simp [hx]
        · simp only [if_neg hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hv : v = v' := heq.1.symm
          have hk : k = k' := heq.2.symm
          subst hv; subst hk
          -- After subst: v' replaced by v, k' replaced by k
          -- h : implementationAux (idx+1) xs = some (v, k)
          have ⟨hge', hlt', hval', heven'⟩ := ih (idx + 1) v k h
          refine ⟨by omega, by simp [List.length_cons]; omega, ?_, heven'⟩
          rw [show k - idx = (k - (idx + 1)) + 1 by omega]
          rw [List.getElem!_cons_succ]
          exact hval'
    · simp only [if_neg hx] at heq
      have ⟨hge, hlt, hval, heven⟩ := ih (idx + 1) v k heq
      refine ⟨by omega, by simp [List.length_cons]; omega, ?_, heven⟩
      rw [show k - idx = (k - (idx + 1)) + 1 by omega]
      rw [List.getElem!_cons_succ]
      exact hval

-- Helper: minimality conditions
private lemma implementationAux_minimal (idx : Nat) (xs : List Nat) :
    ∀ v k, implementationAux idx xs = some (v, k) →
    (∀ j, j < xs.length → j < k - idx → (xs[j]! % 2 = 1 ∨ v < xs[j]!)) ∧
    (∀ m, m < xs.length → xs[m]! % 2 = 0 → v ≤ xs[m]!) := by
  induction xs generalizing idx with
  | nil => simp [implementationAux]
  | cons x xs ih =>
    intro v k heq
    unfold implementationAux at heq
    by_cases hx : x % 2 = 0
    · simp only [if_pos hx] at heq
      cases h : implementationAux (idx + 1) xs with
      | none =>
        simp only [h, Option.some.injEq, Prod.mk.injEq] at heq
        have hv : v = x := heq.1.symm
        have hk : k = idx := heq.2.symm
        rw [implementationAux_none_iff] at h
        constructor
        · intro j hj hjk
          rw [hk] at hjk; simp at hjk
        · intro m hm heven
          rw [hv]
          cases m with
          | zero => simp
          | succ m =>
            simp only [List.length_cons] at hm
            rw [List.getElem!_cons_succ] at heven
            have hodd := h m (by omega)
            omega
      | some p =>
        obtain ⟨v', k'⟩ := p
        simp only [h] at heq
        by_cases hle : x ≤ v'
        · simp only [if_pos hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hv : v = x := heq.1.symm
          have hk : k = idx := heq.2.symm
          have hih := ih (idx + 1) v' k' h
          constructor
          · intro j hj hjk
            rw [hk] at hjk; simp at hjk
          · intro m hm heven
            rw [hv]
            cases m with
            | zero => simp
            | succ m =>
              simp only [List.length_cons] at hm
              rw [List.getElem!_cons_succ] at heven
              have := hih.2 m (by omega) heven
              rw [List.getElem!_cons_succ]
              omega
        · simp only [if_neg hle, Option.some.injEq, Prod.mk.injEq] at heq
          have hv : v = v' := heq.1.symm
          have hk : k = k' := heq.2.symm
          rw [hv, hk]
          -- After rw: goal has v' and k' instead of v and k
          have hih := ih (idx + 1) v' k' h
          constructor
          · intro j hj hjk
            cases j with
            | zero =>
              simp; right; omega
            | succ j =>
              simp only [List.length_cons] at hj
              rw [List.getElem!_cons_succ]
              have hj_lt : j < k' - (idx + 1) := by omega
              exact hih.1 j (by omega) hj_lt
          · intro m hm heven
            cases m with
            | zero =>
              simp; omega
            | succ m =>
              simp only [List.length_cons] at hm
              rw [List.getElem!_cons_succ] at heven
              rw [List.getElem!_cons_succ]
              exact hih.2 m (by omega) heven
    · simp only [if_neg hx] at heq
      have hih := ih (idx + 1) v k heq
      have hge := implementationAux_idx_ge (idx + 1) xs v k heq
      constructor
      · intro j hj hjk
        cases j with
        | zero =>
          simp; left; omega
        | succ j =>
          simp only [List.length_cons] at hj
          rw [List.getElem!_cons_succ]
          have hj_lt2 : j < k - (idx + 1) := by omega
          exact hih.1 j (by omega) hj_lt2
      · intro m hm heven
        cases m with
        | zero =>
          simp at heven; omega
        | succ m =>
          simp only [List.length_cons] at hm
          rw [List.getElem!_cons_succ] at heven
          rw [List.getElem!_cons_succ]
          exact hih.2 m (by omega) heven

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(numbers: List Nat)
: Spec.problem_spec Impl.implementation numbers
:= by
  intro h_pre
  unfold Spec.postcondition implementation
  cases h : implementationAux 0 numbers with
  | none =>
    refine ⟨?_, ?_⟩
    · constructor
      · intro _
        exact (implementationAux_none_iff 0 numbers).mp h
      · intro _; simp
    · constructor
      · intro hlen; simp at hlen
      · intro ⟨i, hi, heven, _, _, _, _⟩
        have hodd := ((implementationAux_none_iff 0 numbers).mp h) i hi
        omega
  | some p =>
    obtain ⟨v, k⟩ := p
    refine ⟨?_, ?_⟩
    · constructor
      · intro hlen; simp at hlen
      · intro hall
        have hno : implementationAux 0 numbers = none :=
          (implementationAux_none_iff 0 numbers).mpr hall
        rw [hno] at h; exact absurd h (by simp)
    · constructor
      · intro _
        -- mp direction: [v, k].length = 2 → ∃ i, ...
        -- Goal uses getD 0
        have ⟨hge, hlt, hval, heven⟩ := implementationAux_val 0 numbers v k h
        have hih := implementationAux_minimal 0 numbers v k h
        simp only [Nat.zero_le, Nat.sub_zero] at hge hlt hval hih
        -- hval : numbers[k]! = v, heven : v % 2 = 0
        have heven' : numbers[k]! % 2 = 0 := by rw [hval]; exact heven
        refine ⟨k, hlt, heven', ?_, ?_, ?_, ?_⟩
        · simp [hval]
        · simp
        · intro j hj hjk
          have := hih.1 j hj hjk
          cases this with
          | inl h => left; exact h
          | inr h => right; rw [hval]; omega
        · intro m hm hm_even
          have := hih.2 m hm hm_even
          rw [hval]; omega
      · intro _; simp

end Proof

end P068
