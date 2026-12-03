import CleverImports

/-
Function: def x_or_y(int n, int x, int y) -> int

A simple program which should return the value of x if n is
a prime number and should return the value of y otherwise.
-/

namespace P150

namespace Spec

-- Ground-truth specification

def precondition
    (n : Int)
    (x : Int)
    (y : Int) : Prop :=
  True

def postcondition
    (n : Int)
    (x : Int)
    (y : Int)
    (h_pre : precondition n x y)
    (implementation :
      (n : Int) →
      (x : Int) →
      (y : Int) →
      (h_pre : precondition n x y) →
      Int)
    (result : Int) : Prop :=
  result = if Nat.Prime n.toNat then x else y

def problem_spec
    (implementation : Int → Int → Int → Int)
    (n : Int)
    (x : Int)
    (y : Int) : Prop :=
  ∀ h_pre : precondition n x y,
    postcondition n x y h_pre
      (fun n x y _ => implementation n x y)
      (implementation n x y)

end Spec

namespace Impl

def implementation (n x y: Int) : Int :=
if Nat.Prime n.toNat then x else y

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n x y: Int)
: Spec.problem_spec Impl.implementation n x y := by
  intro _
  rfl

end Proof

end P150
