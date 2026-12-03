import CleverImports

/-
Function: def is_sorted(lst: List[int]) -> Bool

Given a list of numbers, return whether or not they are sorted
in non-decreasing order. Return false if any value occurs more than twice.
The input contains only non-negative integers.
-/

namespace P126

namespace Spec

-- Ground-truth specification

def precondition
    (lst : List Int) : Prop :=
  ∀ x ∈ lst, 0 ≤ x

def postcondition
    (lst : List Int)
    (h_pre : precondition lst)
    (implementation :
      (lst : List Int) →
      (h_pre : precondition lst) →
      Bool)
    (result : Bool) : Prop :=
  let sorted_ascending := lst.Sorted (· ≤ ·)
    let ms := Multiset.ofList lst
    let multiple_duplicates := ∃ i, i ∈ lst ∧ 2 < ms.count i
    (result → sorted_ascending) ∧
    (result → ¬multiple_duplicates) ∧
    (multiple_duplicates → ¬result) ∧
    (¬sorted_ascending → ¬result)

def problem_spec
    (implementation : List Int → Bool)
    (lst : List Int) : Prop :=
  ∀ h_pre : precondition lst,
    postcondition lst h_pre
      (fun lst _ => implementation lst)
      (implementation lst)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (lst : List Int) : Bool :=
  decide (lst.Sorted (· ≤ ·)) && lst.all (fun x => decide (lst.count x ≤ 2))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(lst: List Int)
: Spec.problem_spec Impl.implementation lst := by
  intro _
  unfold Spec.postcondition
  dsimp only
  have hgood : implementation lst = true →
      lst.Sorted (· ≤ ·) ∧ ¬ ∃ i, i ∈ lst ∧ 2 < (Multiset.ofList lst).count i := by
    simp only [implementation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    rintro ⟨i, hi, hn⟩
    have := hc i hi
    rw [Multiset.coe_count] at hn
    omega
  exact ⟨fun h => (hgood h).1, fun h => (hgood h).2,
    fun h hd => (hgood hd).2 h, fun h hd => h (hgood hd).1⟩

end Proof

end P126
