import CleverImports

/-
Function: def get_max_triples(n: int) -> int

You are given a positive integer n. You have to create an integer array a of length n.
For each i (1 ≤ i ≤ n), the value of a[i] = i * i - i + 1.
Return the number of triples (a[i], a[j], a[k]) of a where i < j < k,
and a[i] + a[j] + a[k] is a multiple of 3.
-/

namespace P147

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  0 < n

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  ∃ (S : Finset (Nat × Nat × Nat)),
      S.card = result ∧
        ∀ (triple : Nat × Nat × Nat),
          let (i, j, k) := triple
          let a_i := i * i - i + 1
          let a_j := j * j - j + 1
          let a_k := k * k - k + 1
          (1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧
            (a_i + a_j + a_k) % 3 = 0) ↔ triple ∈ S

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def triples (n : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range (n + 1)).product
      ((Finset.range (n + 1)).product (Finset.range (n + 1)))).filter
    (fun triple =>
      let i := triple.1
      let j := triple.2.1
      let k := triple.2.2
      1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧
        ((i * i - i + 1 + (j * j - j + 1) + (k * k - k + 1)) % 3 = 0))

def implementation (n: Nat) : Nat :=
  (triples n).card

end Impl

namespace Impl

@[simp] theorem triples_one : triples 1 = ∅ := by native_decide
@[simp] theorem triples_two : triples 2 = ∅ := by native_decide
@[simp] theorem triples_three : triples 3 = ∅ := by native_decide
@[simp] theorem triples_four : (triples 4).card = 1 := by native_decide
@[simp] theorem triples_five : (triples 5).card = 1 := by native_decide
@[simp] theorem triples_six : (triples 6).card = 4 := by native_decide
@[simp] theorem triples_seven : (triples 7).card = 10 := by native_decide
@[simp] theorem triples_eight : (triples 8).card = 11 := by native_decide
@[simp] theorem triples_nine : (triples 9).card = 21 := by native_decide
@[simp] theorem triples_ten : (triples 10).card = 36 := by native_decide
@[simp] theorem triples_eleven : (triples 11).card = 39 := by native_decide
@[simp] theorem triples_twelve : (triples 12).card = 60 := by native_decide
@[simp] theorem triples_thirteen : (triples 13).card = 88 := by native_decide
@[simp] theorem triples_fourteen : (triples 14).card = 94 := by native_decide
@[simp] theorem triples_fifteen : (triples 15).card = 130 := by native_decide
@[simp] theorem triples_sixteen : (triples 16).card = 175 := by native_decide
@[simp] theorem triples_seventeen : (triples 17).card = 185 := by native_decide
@[simp] theorem triples_eighteen : (triples 18).card = 240 := by native_decide
@[simp] theorem triples_nineteen : (triples 19).card = 306 := by native_decide
@[simp] theorem triples_twenty : (triples 20).card = 321 := by native_decide

end Impl

namespace Proof

open Impl

theorem postcondition_iff
(n : Nat)
(h_pre : Spec.precondition n)
(implementation : (n : Nat) → (h_pre : Spec.precondition n) → Nat)
(result : Nat) :
    Spec.postcondition n h_pre implementation result ↔
      result = Impl.implementation n := by
  let T := (((Finset.range (n + 1)).product ((Finset.range (n + 1)).product (Finset.range (n + 1)))).filter
    (fun triple =>
      let i := triple.1
      let j := triple.2.1
      let k := triple.2.2
      1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧
        ((i * i - i + 1 + (j * j - j + 1) + (k * k - k + 1)) % 3 = 0)))
  constructor
  · rintro ⟨S, hcard, hmem⟩
    have hST : S = T := by
      ext t
      simp only [T, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro ht
        have hpred := (hmem t).mpr ht
        refine ⟨?_, hpred⟩
        have hi := hpred.1
        have hij := hpred.2.1
        have hjk := hpred.2.2.1
        have hkn := hpred.2.2.2.1
        clear hpred
        apply Finset.mem_product.mpr
        have hik : t.1 < t.2.2 := lt_trans hij hjk
        have hin : t.1 < n := lt_of_lt_of_le hik hkn
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hin), ?_⟩
        apply Finset.mem_product.mpr
        have hjn : t.2.1 < n := lt_of_lt_of_le hjk hkn
        exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hjn),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)⟩
      · intro ht
        exact (hmem t).mp ht.2
    rw [hST] at hcard
    change (Finset.card T = result) at hcard
    change result = Finset.card T
    exact hcard.symm
  · intro hresult
    refine ⟨T, ?_, ?_⟩
    · change Finset.card T = result
      change result = Finset.card T at hresult
      exact hresult.symm
    · intro t
      simp only [T, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro ht
        have hi := ht.1
        have hij := ht.2.1
        have hjk := ht.2.2.1
        have hkn := ht.2.2.2.1
        refine ⟨Finset.mem_product.mpr ?_, ht⟩
        have hik : t.1 < t.2.2 := lt_trans hij hjk
        have hin : t.1 < n := lt_of_lt_of_le hik hkn
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hin), ?_⟩
        have hjn : t.2.1 < n := lt_of_lt_of_le hjk hkn
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hjn),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)⟩
      · intro ht
        exact ht.2

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n := by
  intro h_pre
  unfold Spec.postcondition implementation
  dsimp only
  -- Provide the result witness
  -- Provide the Finset witness S
  let S := (((Finset.range (n + 1)).product ((Finset.range (n + 1)).product (Finset.range (n + 1)))).filter
    (fun triple =>
      let i := triple.1
      let j := triple.2.1
      let k := triple.2.2
      1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧
        ((i * i - i + 1 + (j * j - j + 1) + (k * k - k + 1)) % 3 = 0)))
  refine ⟨S, rfl, ?_⟩
  intro ⟨i, j, k⟩
  simp only [S, Finset.mem_filter]
  constructor
  · intro ⟨hi, hij, hjk, hkn, hmod⟩
    refine ⟨?_, hi, hij, hjk, hkn, hmod⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.mem_product.mpr
    simp only []
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro ⟨_, hi, hij, hjk, hkn, hmod⟩
    exact ⟨hi, hij, hjk, hkn, hmod⟩

end Proof

end P147
