import CleverImports

/-
Function: def iscube(a: int) -> bool

Write a function that takes an integer a and returns True if this integer is a cube of some integer number.
Note: you may assume the input is always valid.

Public examples
iscube(1) → True
iscube(2) → False
iscube(-1) → True
iscube(64) → True
iscube(0) → True
iscube(180) → False
-/

namespace P077

namespace Spec

-- Ground-truth specification

def precondition
    (a : Int) : Prop :=
  True

def postcondition
    (a : Int)
    (h_pre : precondition a)
    (implementation :
      (a : Int) →
      (h_pre : precondition a) →
      Bool)
    (result : Bool) : Prop :=
  result ↔ ∃ n : Int, a = n ^ 3

def problem_spec
    (implementation : Int → Bool)
    (a : Int) : Prop :=
  ∀ h_pre : precondition a,
    postcondition a h_pre
      (fun a _ => implementation a)
      (implementation a)

end Spec

namespace Impl

def implementation (a: Int) : Bool :=
  (List.range (a.natAbs + 1)).any (fun k =>
    let n : Int := k
    a = n^3 || a = (-n)^3)

-- Helper: n.natAbs ≤ (n^3).natAbs
lemma natAbs_le_of_cube (n : Int) : n.natAbs ≤ (n ^ 3).natAbs := by
  rw [Int.natAbs_pow]
  apply Nat.le_self_pow
  norm_num

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a: Int)
: Spec.problem_spec Impl.implementation a
:= by
  intro h_pre
  unfold Spec.postcondition
  simp only [implementation]
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk_lt, hk | hk⟩
    · exact ⟨(k : Int), hk⟩
    · exact ⟨-((k : Int)), by push_cast at hk ⊢; linarith⟩
  · rintro ⟨n, hn⟩
    refine ⟨n.natAbs, ?_, ?_⟩
    · have h := natAbs_le_of_cube n
      rw [← hn] at h
      omega
    · rcases Int.natAbs_eq n with h | h
      · left
        have hnn : (n.natAbs : Int) = n := by omega
        rw [hnn]; exact hn
      · right
        have hnn : (n.natAbs : Int) = -n := by omega
        rw [hnn]
        push_cast
        ring_nf
        ring_nf at hn
        linarith

end Proof

end P077
