import CleverImports

/-
Function: def valid_date(date: str) -> Bool

You have to write a function which validates a given date string and
returns True if the date is valid otherwise False.
The date is valid if all of the following rules are satisfied:
1. The date string is not empty.
2. The number of days is not less than 1 or higher than 31 days for months 1,3,5,7,8,10,12. And the number of days is not less than 1 or higher than 30 days for months 4,6,9,11. And, the number of days is not less than 1 or higher than 29 for the month 2.
3. The months should not be less than 1 or higher than 12.
4. The date must have exactly the format mm-dd-yyyy, with two ASCII digits
   for the month, two for the day and four for the year. February allows
   day 29 regardless of the year.
-/

namespace P124

namespace Spec

-- Ground-truth specification

def precondition
    (date : String) : Prop :=
  True

def postcondition
    (date : String)
    (h_pre : precondition date)
    (implementation :
      (date : String) →
      (h_pre : precondition date) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      ∃ m1 m2 sep1 d1 d2 sep2 y1 y2 y3 y4 : Char,
        date = String.mk [m1, m2, sep1, d1, d2, sep2, y1, y2, y3, y4] ∧
        sep1 = '-' ∧ sep2 = '-' ∧
        [m1, m2, d1, d2, y1, y2, y3, y4].all Char.isDigit ∧
        let month := (String.mk [m1, m2]).toNat!
        let day := (String.mk [d1, d2]).toNat!
        1 ≤ month ∧ month ≤ 12 ∧
        (month ∈ ({4, 6, 9, 11} : List Nat) → 1 ≤ day ∧ day ≤ 30) ∧
        (month ∈ ({1, 3, 5, 7, 8, 10, 12} : List Nat) → 1 ≤ day ∧ day ≤ 31) ∧
        (month ∈ ({2} : List Nat) → 1 ≤ day ∧ day ≤ 29)

def problem_spec
    (implementation : String → Bool)
    (date : String) : Prop :=
  ∀ h_pre : precondition date,
    postcondition date h_pre
      (fun date _ => implementation date)
      (implementation date)

end Spec

namespace Impl

def implementation (date: String) : Bool :=
  match date.toList with
  | [m1, m2, '-', d1, d2, '-', y1, y2, y3, y4] =>
    if [m1, m2, d1, d2, y1, y2, y3, y4].all Char.isDigit then
      let month := (String.mk [m1, m2]).toNat!
      let day := (String.mk [d1, d2]).toNat!
      1 ≤ month ∧ month ≤ 12 ∧
        (if month = 2 then
          1 ≤ day ∧ day ≤ 29
        else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then
          1 ≤ day ∧ day ≤ 30
        else
          1 ≤ day ∧ day ≤ 31)
    else
      false
  | _ => false

private lemma mem_4611_iff {month : Nat} :
    month ∈ ({4, 6, 9, 11}: List Nat) ↔ month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 := by
  rw [show ({4, 6, 9, 11} : List Nat) = [4, 6, 9, 11] from rfl]
  simp only [List.mem_cons, List.mem_nil_iff, or_false]

private lemma mem_13578_iff {month : Nat} :
    month ∈ ({1, 3, 5, 7, 8, 10, 12}: List Nat) ↔
    month = 1 ∨ month = 3 ∨ month = 5 ∨ month = 7 ∨ month = 8 ∨ month = 10 ∨ month = 12 := by
  rw [show ({1, 3, 5, 7, 8, 10, 12} : List Nat) = [1, 3, 5, 7, 8, 10, 12] from rfl]
  simp only [List.mem_cons, List.mem_nil_iff, or_false]

private lemma mem_2_iff {month : Nat} : month ∈ ({2}: List Nat) ↔ month = 2 := by
  rw [show ({2} : List Nat) = [2] from rfl]
  simp only [List.mem_singleton]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(date: String)
: Spec.problem_spec Impl.implementation date := by
  intro h_pre
  unfold Spec.postcondition
  simp only [implementation]
  constructor
  · -- Forward: implementation = true → spec
    intro h
    simp only [String.toList] at h
    split at h
    case h_1 m1 m2 d1 d2 y1 y2 y3 y4 heq =>
      -- split_ifs creates 3 cases (hdig=false is auto-closed)
      split_ifs at h with hdig h2 h4611
      · -- Case 1: hdig = true, h2 = true (month = 2)
        simp only [decide_eq_true_eq] at h
        obtain ⟨hm1, hm12, hday⟩ := h
        refine ⟨m1, m2, '-', d1, d2, '-', y1, y2, y3, y4, ?_, rfl, rfl, hdig, hm1, hm12, ?_, ?_, ?_⟩
        · cases date; simp at heq ⊢; exact heq
        · intro hmem; rw [mem_4611_iff] at hmem
          rcases hmem with hh | hh | hh | hh <;> omega
        · intro hmem; rw [mem_13578_iff] at hmem
          rcases hmem with hh | hh | hh | hh | hh | hh | hh <;> omega
        · intro _; exact hday
      · -- Case 2: hdig = true, h2 = false, h4611 = true (month ∈ {4,6,9,11})
        simp only [decide_eq_true_eq] at h
        obtain ⟨hm1, hm12, hday⟩ := h
        refine ⟨m1, m2, '-', d1, d2, '-', y1, y2, y3, y4, ?_, rfl, rfl, hdig, hm1, hm12, ?_, ?_, ?_⟩
        · cases date; simp at heq ⊢; exact heq
        · intro _; exact hday
        · intro hmem; rw [mem_13578_iff] at hmem
          rcases hmem with hh | hh | hh | hh | hh | hh | hh
          all_goals (rcases h4611 with h4 | h6 | h9 | h11 <;> omega)
        · intro hmem; rw [mem_2_iff] at hmem; omega
      · -- Case 3: hdig = true, h2 = false, h4611 = false (else)
        simp only [decide_eq_true_eq] at h
        obtain ⟨hm1, hm12, hday⟩ := h
        refine ⟨m1, m2, '-', d1, d2, '-', y1, y2, y3, y4, ?_, rfl, rfl, hdig, hm1, hm12, ?_, ?_, ?_⟩
        · cases date; simp at heq ⊢; exact heq
        · intro hmem; rw [mem_4611_iff] at hmem
          push_neg at h4611
          rcases hmem with hh | hh | hh | hh
          all_goals (obtain ⟨h4, h6, h9, h11⟩ := h4611; omega)
        · intro _; exact hday
        · intro hmem; rw [mem_2_iff] at hmem; omega
    case h_2 => simp at h
  · -- Backward: spec → implementation = true
    intro ⟨m1, m2, sep1, d1, d2, sep2, y1, y2, y3, y4,
      hdate, hsep1, hsep2, hdig, hm1, hm12, h4611, h13578, h2⟩
    subst hsep1; subst hsep2
    have hlist : date.data = [m1, m2, '-', d1, d2, '-', y1, y2, y3, y4] := by
      cases date; simp at hdate ⊢; exact hdate
    simp only [String.toList, hlist]
    rw [if_pos hdig]
    simp only [decide_eq_true_eq]
    set month := (String.mk [m1, m2]).toNat!
    set day := (String.mk [d1, d2]).toNat!
    refine ⟨hm1, hm12, ?_⟩
    by_cases hm2 : month = 2
    · simp [hm2]
      apply h2
      rw [mem_2_iff]; exact hm2
    · simp [hm2]
      by_cases hm4611 : month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11
      · simp [hm4611]
        apply h4611
        rw [mem_4611_iff]; exact hm4611
      · push_neg at hm4611
        simp [hm4611]
        apply h13578
        rw [mem_13578_iff]
        obtain ⟨h4, h6, h9, h11⟩ := hm4611
        omega

end Proof

end P124
