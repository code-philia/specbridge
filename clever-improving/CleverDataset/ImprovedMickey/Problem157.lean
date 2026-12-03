import CleverImports

/-
Function: def right_angle_triangle(a: Nat, b: Nat, c: Nat) -> Bool

Given three positive integer side lengths. Return True if the three
sides form a right-angled triangle, False otherwise.
A right-angled triangle is a triangle in which one angle is right angle or
90 degree.
-/

namespace P157

namespace Spec

-- Ground-truth specification

def precondition
    (a : Nat)
    (b : Nat)
    (c : Nat) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c

def postcondition
    (a : Nat)
    (b : Nat)
    (c : Nat)
    (h_pre : precondition a b c)
    (implementation :
      (a : Nat) →
      (b : Nat) →
      (c : Nat) →
      (h_pre : precondition a b c) →
      Bool)
    (result : Bool) : Prop :=
  result = true ↔
      (a * a + b * b = c * c) ∨
      (a * a + c * c = b * b) ∨
      (b * b + c * c = a * a)

def problem_spec
    (implementation : Nat → Nat → Nat → Bool)
    (a : Nat)
    (b : Nat)
    (c : Nat) : Prop :=
  ∀ h_pre : precondition a b c,
    postcondition a b c h_pre
      (fun a b c _ => implementation a b c)
      (implementation a b c)

end Spec

namespace Impl

def implementation (a b c: Nat) : Bool :=
  (0 < a) && (0 < b) && (0 < c) &&
  (((a * a + b * b) == (c * c)) ||
   ((a * a + c * c) == (b * b)) ||
   ((b * b + c * c) == (a * a)))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(a b c: Nat)
: Spec.problem_spec Impl.implementation a b c := by
  intro h_pre
  unfold Spec.precondition at h_pre
  simp [Spec.postcondition, implementation, h_pre.1, h_pre.2.1, h_pre.2.2, or_assoc]

end Proof

end P157
