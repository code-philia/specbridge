import CleverImports

/-
Function: def max_element(l: list)

Return the largest element of a nonempty list.

Public examples
max_element([1, 2, 3]) → 3
max_element([5, 3, -5, 2, -3, 3, 9, 0, 123, 1, -10]) → 123
-/

namespace P035

namespace Spec

-- Ground-truth specification

def precondition
    (l : List Int) : Prop :=
  -- maximum is only defined for non-empty lists
  l.length > 0
  -- result should be the largest element in l

def postcondition
    (l : List Int)
    (h_pre : precondition l)
    (implementation :
      (l : List Int) →
      (h_pre : precondition l) →
      Int)
    (result : Int) : Prop :=
  -- maximum is only defined for non-empty lists
  -- every element is no larger than result
    (∀ i, i < l.length → l.get! i ≤ result) ∧
    -- result must be an element of the list
    (∃ i, i < l.length ∧ l.get! i = result)

def problem_spec
    (implementation : List Int → Int)
    (l : List Int) : Prop :=
  ∀ h_pre : precondition l,
    postcondition l h_pre
      (fun l _ => implementation l)
      (implementation l)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (l: List Int) : Int :=
match List.maximum l with
| none => panic! "empty list"
| some x => x

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(l: List Int)
: Spec.problem_spec Impl.implementation l
:=
by
  intro h_pre
  unfold Spec.postcondition
  have hne : l ≠ [] := List.length_pos_iff.mp h_pre
  have hbot : l.maximum ≠ ⊥ := by
    unfold List.maximum
    have h := (List.argmax_eq_none (f := id) (l := l)).not.mpr hne
    intro heq
    apply h
    exact_mod_cast heq
  obtain ⟨m, hm⟩ : ∃ m : Int, l.maximum = ↑m := by
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hbot
    exact ⟨a, ha.symm⟩
  rw [List.maximum_eq_coe_iff] at hm
  obtain ⟨hmem, hle⟩ := hm
  have himpl : Impl.implementation l = m := by
    simp [Impl.implementation, show l.maximum = ↑m from List.maximum_eq_coe_iff.mpr ⟨hmem, hle⟩]
  rw [himpl]
  refine ⟨?_, ?_⟩
  · intro i hi
    have hmem_i : l[i]! ∈ l := by
      rw [getElem!_pos l i hi]
      exact List.getElem_mem hi
    have : l[i]! ≤ m := hle (l[i]!) hmem_i
    simpa [List.get!_eq_getElem!] using this
  · rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hget⟩ := hmem
    refine ⟨i, hi, ?_⟩
    have : l[i]! = m := by
      rw [getElem!_pos l i hi]
      exact hget
    simpa [List.get!_eq_getElem!] using this

end Proof

end P035
