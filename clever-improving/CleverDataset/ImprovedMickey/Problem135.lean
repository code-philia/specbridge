import CleverImports

/-
Function: def can_arrange(arr: List[int]) -> int

Create a function which returns the largest index of an element which
is not greater than or equal to the element immediately preceding it. If
no such element exists then return -1. The given array will not contain
duplicate values. Indices are zero-based.
-/

namespace P135

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  ¬arr.any (fun x => 1 < arr.count x)

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      Int)
    (result : Int) : Prop :=
  (result = -1 ∧
      ∀ i : Nat, 1 ≤ i → i < arr.length → ¬(arr[i]! < arr[i - 1]!)) ∨
    (∃ i : Nat,
      1 ≤ i ∧
      i < arr.length ∧
      result = Int.ofNat i ∧
      arr[i]! < arr[i - 1]! ∧
      ∀ j : Nat, i < j → j < arr.length → ¬(arr[j]! < arr[j - 1]!))

def problem_spec
    (implementation : List Int → Int)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

-- Ground-truth implementation
def descents (arr : List Int) : Finset Nat :=
  (Finset.range arr.length).filter (fun i => 1 ≤ i ∧ arr[i]! < arr[i - 1]!)

def implementation (arr : List Int) : Int :=
  if h : (descents arr).Nonempty then Int.ofNat ((descents arr).max' h) else -1

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr := by
  intro _
  unfold Spec.postcondition implementation
  split_ifs with h
  · right
    have hm := Finset.max'_mem (descents arr) h
    have hf := Finset.mem_filter.mp hm
    have hc := And.intro (Finset.mem_range.mp hf.1) hf.2
    refine ⟨_, hc.2.1, hc.1, rfl, hc.2.2, ?_⟩
    intro j hj hlen hdesc
    have hmem : j ∈ descents arr :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, by omega, hdesc⟩
    have := Finset.le_max' (descents arr) j hmem
    omega
  · left
    refine ⟨rfl, ?_⟩
    intro i hi hlen hdesc
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hi, hdesc⟩⟩

end Proof

end P135
