import CleverImports

/-
Function: def make_a_pile(n: int) -> List[int]

Given a positive integer n, you have to make a pile of n levels of stones.
The first level has n stones.
The number of stones in the next level is:
  - the next odd number if n is odd.
  - the next even number if n is even.
Return the number of stones in each level in a list, where element at index
i represents the number of stones in the level (i+1).
-/

namespace P100

namespace Spec

-- Ground-truth specification

def precondition
    (n : Int) : Prop :=
  0 < n

def postcondition
    (n : Int)
    (h_pre : precondition n)
    (implementation :
      (n : Int) →
      (h_pre : precondition n) →
      List Int)
    (result : List Int) : Prop :=
  result.length = n.toNat ∧
    result[0]! = n ∧
    ∀ i : Nat, (1 ≤ i ∧ i < result.length) →
      result[i]! = result[i - 1]! + 2

def problem_spec
    (implementation : Int → List Int)
    (n : Int) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

def implementation (n: Int) : List Int :=
  (List.range n.toNat).map (fun i => n + 2 * (Int.ofNat i))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Int)
: Spec.problem_spec Impl.implementation n
:= by
  intro h_pre
  unfold Spec.postcondition
  have hn : 0 < n.toNat := by
    unfold Spec.precondition at h_pre
    omega
  have hlen : (implementation n).length = n.toNat := by
    simp [implementation]
  have hget : ∀ i, i < n.toNat →
      (implementation n)[i]! = n + 2 * (i : Int) := by
    intro i hi
    simp [implementation, getElem!_pos, hi]
  refine ⟨hlen, ?_, ?_⟩
  · simpa using hget 0 hn
  · intro i ⟨hi, hil⟩
    rw [hget i (by omega), hget (i - 1) (by omega)]
    have hcast : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
    rw [hcast]
    ring

end Proof

end P100
