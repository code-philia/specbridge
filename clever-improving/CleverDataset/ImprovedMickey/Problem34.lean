import CleverImports

/-
Function: def unique(l: list)

Return sorted unique elements in a list.

Public examples
unique([5, 3, 5, 2, 3, 3, 9, 0, 123]) → [0, 2, 3, 5, 9, 123]
-/

namespace P034

namespace Spec

-- Ground-truth specification

def precondition
    (l : List Int) : Prop :=
  -- no input restriction
  True
  -- result should be the sorted set of unique elements of l

def postcondition
    (l : List Int)
    (h_pre : precondition l)
    (implementation :
      (l : List Int) →
      (h_pre : precondition l) →
      List Int)
    (result : List Int) : Prop :=
  -- no input restriction
  -- result contains exactly the elements from input
    (∀ x, x ∈ result ↔ x ∈ l) ∧
    -- every element appears only once
    (∀ x, x ∈ result → result.count x = 1) ∧
    -- result is sorted increasingly
    List.Sorted Int.le result

def problem_spec
    (implementation : List Int → List Int)
    (l : List Int) : Prop :=
  ∀ h_pre : precondition l,
    postcondition l h_pre
      (fun l _ => implementation l)
      (implementation l)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (l: List Int) : List Int :=
l.eraseDup.mergeSort

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(l: List Int)
: Spec.problem_spec Impl.implementation l
:=
by
  intro h_pre
  unfold Spec.postcondition Impl.implementation
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [List.mem_mergeSort]
    simp [List.eraseDup, List.pwFilter]
    exact List.mem_dedup
  · intro x hx
    have hnd : (l.eraseDup.mergeSort).Nodup := by
      rw [List.nodup_mergeSort]
      simp [List.eraseDup, List.pwFilter]
      exact List.nodup_dedup l
    exact List.count_eq_one_of_mem hnd hx
  · have := List.sorted_mergeSort' (· ≤ ·) l.eraseDup (α := Int)
    convert this

end Proof

end P034
