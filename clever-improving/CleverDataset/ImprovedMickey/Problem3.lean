import CleverImports

/-
Function: def below_zero(operations: List[int]) -> bool

Start with a balance of zero and apply the signed operations in input order.
Return True if the running balance ever becomes negative, even if a later deposit
restores it. Otherwise return False.

Public examples
below_zero([1, 2, 3]) → False
below_zero([1, 2, -4, 5]) → True
-/

namespace P003

namespace Spec

def precondition (operations : List Int) : Prop := True

def postcondition
    (operations : List Int)
    (h_pre : precondition operations)
    (implementation :
      (operations : List Int) →
      (h_pre : precondition operations) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
    ∃ i : Nat, i ≤ operations.length ∧
      (operations.take i).sum < 0

def problem_spec
    (implementation : List Int → Bool)
    (operations : List Int) : Prop :=
  ∀ h_pre : precondition operations,
    postcondition operations h_pre
      (fun operations _ => implementation operations)
      (implementation operations)

end Spec

namespace Impl

def implementation (operations : List Int) : Bool :=
  let rec check (ops : List Int) (acc : Int) : Bool :=
    match ops with
    | [] => false
    | op :: ops' =>
        let new_acc := acc + op
        if new_acc < 0 then true else check ops' new_acc
  check operations 0

end Impl

namespace Proof

private def reference_spec
-- function signature
(impl: List Int → Bool)
-- inputs
(operations: List Int) :=
-- spec
let below_zero_condition := ∃ i, i ≤ operations.length ∧
(operations.take i).sum < 0;
let spec (result: Bool) :=
if result then below_zero_condition else ¬below_zero_condition;
-- program terminates
∃ result, impl operations = result ∧
-- return value satisfies spec
spec result


-- Helper lemma: check ops acc = true ↔ ∃ i with 1 ≤ i ≤ ops.length, acc + (take i ops).sum < 0
private lemma check_iff (ops : List Int) (acc : Int) :
    Impl.implementation.check ops acc = true ↔
    ∃ i, 1 ≤ i ∧ i ≤ ops.length ∧ acc + (ops.take i).sum < 0 := by
  induction ops generalizing acc with
  | nil =>
    simp [Impl.implementation.check]
  | cons op ops' ih =>
    simp only [Impl.implementation.check, List.length_cons]
    constructor
    · intro h
      split_ifs at h with hlt
      · refine ⟨1, le_refl 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        simp [List.take_succ_cons, List.take_zero]
        linarith
      · rw [ih] at h
        obtain ⟨i, hi1, hi_le, hi_sum⟩ := h
        refine ⟨i + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hi_le, ?_⟩
        rw [List.take_succ_cons]
        simp [List.sum_cons]
        linarith
    · intro ⟨i, hi1, hi_le, hi_sum⟩
      split_ifs with hlt
      · rfl
      · push_neg at hlt
        rw [ih]
        cases i with
        | zero => omega
        | succ i' =>
          rw [List.take_succ_cons] at hi_sum
          simp [List.sum_cons] at hi_sum
          cases i' with
          | zero =>
            simp at hi_sum
            linarith
          | succ i'' =>
            refine ⟨i'' + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.lt_succ_iff.mp hi_le, ?_⟩
            linarith

-- Correctness theorem: Impl.implementation satisfies reference_spec
private theorem reference_correctness
(operations: List Int)
: reference_spec Impl.implementation operations
:= by
  unfold reference_spec Impl.implementation
  simp only
  refine ⟨Impl.implementation.check operations 0, rfl, ?_⟩
  have equiv : (∃ i, i ≤ operations.length ∧ (operations.take i).sum < 0) ↔
               (∃ i, 1 ≤ i ∧ i ≤ operations.length ∧ (operations.take i).sum < 0) := by
    constructor
    · intro ⟨i, hi_le, hi_sum⟩
      cases i with
      | zero => simp at hi_sum
      | succ i' => exact ⟨i' + 1, Nat.succ_le_succ (Nat.zero_le _), hi_le, hi_sum⟩
    · intro ⟨i, _, hi_le, hi_sum⟩
      exact ⟨i, hi_le, hi_sum⟩
  have key : Impl.implementation.check operations 0 = true ↔
             ∃ i, 1 ≤ i ∧ i ≤ operations.length ∧ (operations.take i).sum < 0 := by
    have := check_iff operations 0
    simp only [zero_add] at this
    exact this
  rcases Bool.eq_false_or_eq_true (Impl.implementation.check operations 0) with hb | hb <;>
  simp only [hb, Bool.false_eq_true, ite_true, ite_false]
  · -- check = true: need below_zero_condition
    rw [equiv]
    exact key.mp hb
  · -- check = false: need ¬below_zero_condition
    rw [equiv]
    intro ⟨i, hi1, hi_le, hi_sum⟩
    have : Impl.implementation.check operations 0 = true := key.mpr ⟨i, hi1, hi_le, hi_sum⟩
    simp [hb] at this




theorem correctness (operations : List Int) :
    Spec.problem_spec Impl.implementation operations := by
  intro h_pre
  obtain ⟨result, heq, hspec⟩ := reference_correctness operations
  change Impl.implementation operations = result at heq
  change (if result then _ else _) at hspec
  change Impl.implementation operations = true ↔ _
  rw [heq]
  cases result <;> simp_all

end Proof

end P003
