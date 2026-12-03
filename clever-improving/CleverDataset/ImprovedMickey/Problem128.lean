import CleverImports

/-
Function: def prod_signs(arr: List[int]) -> Optional[int]

You are given an array arr of integers and you need to return
sum of magnitudes of integers multiplied by product of all signs
of each number in the array, represented by 1, -1 or 0.
Note: return None for empty arr.
-/

namespace P128

namespace Spec

-- Ground-truth specification

def precondition
    (arr : List Int) : Prop :=
  True

def postcondition
    (arr : List Int)
    (h_pre : precondition arr)
    (implementation :
      (arr : List Int) →
      (h_pre : precondition arr) →
      Option Int)
    (result : Option Int) : Prop :=
  match result with
    | none => arr = []
    | some value =>
        let magnitude_sum := (arr.map (fun x => Int.ofNat x.natAbs)).sum
        let neg_count_odd := (arr.filter (fun x => x < 0)).length % 2 = 1
        let has_zero := 0 ∈ arr
        (value < 0 ↔ (neg_count_odd ∧ ¬has_zero) ∧ value = magnitude_sum * -1) ∧
        (0 < value ↔ (¬neg_count_odd ∧ ¬has_zero) ∧ value = magnitude_sum) ∧
        (value = 0 ↔ has_zero)

def problem_spec
    (implementation : List Int → Option Int)
    (arr : List Int) : Prop :=
  ∀ h_pre : precondition arr,
    postcondition arr h_pre
      (fun arr _ => implementation arr)
      (implementation arr)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (arr: List Int) : Option Int :=
  match arr with
  | [] => none
  | _ =>
      let magnitude_sum : Int := (arr.map (fun x => Int.ofNat x.natAbs)).sum
      let neg_count_odd := (arr.filter (fun x => x < 0)).length % 2 = 1
      let has_zero := 0 ∈ arr
      let sign : Int := if has_zero then 0 else if neg_count_odd then -1 else 1
      some (magnitude_sum * sign)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(arr: List Int)
: Spec.problem_spec Impl.implementation arr := by
  intro _
  unfold Spec.postcondition implementation
  cases arr with
  | nil => rfl
  | cons a tail =>
    dsimp only
    have hpos (hz : (0 : Int) ∉ a :: tail) :
        0 < ((a :: tail).map (fun x => Int.ofNat x.natAbs)).sum := by
      have ha : a ≠ 0 := by intro he; apply hz; simp [he]
      have htail : 0 ≤ (tail.map (fun x => Int.ofNat x.natAbs)).sum :=
        List.sum_nonneg (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact Int.natCast_nonneg _)
      have habs : 0 < (Int.ofNat a.natAbs) := by
        exact Int.ofNat_lt.mpr (Int.natAbs_pos.mpr ha)
      simp only [List.map_cons, List.sum_cons]
      omega
    split_ifs with hz ho
    · simp [hz]
    · have hp := hpos hz
      simp only [Int.mul_neg, mul_one]
      constructor
      · constructor
        · intro _; exact ⟨⟨ho, hz⟩, by trivial⟩
        · intro _; omega
      · constructor
        · constructor
          · intro h; omega
          · rintro ⟨⟨hn, _⟩, _⟩; exact (hn ho).elim
        · constructor
          · intro h; omega
          · intro h; exact (hz h).elim
    · have hp := hpos hz
      simp only [mul_one]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h; omega
        · rintro ⟨⟨h, _⟩, _⟩; exact (ho h).elim
      · constructor
        · intro _; exact ⟨⟨ho, hz⟩, by trivial⟩
        · intro _; exact hp
      · constructor
        · intro h; omega
        · intro h; exact (hz h).elim

end Proof

end P128
