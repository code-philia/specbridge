import CleverImports

/-
Function: def car_race_collision(x: Nat) -> Nat

Two groups of n cars approach each other on an infinitely long straight road.
The cars in one group drive left to right and those in the other drive right to
left, all at the same speed. Cars continue on their trajectories after each
collision. Return the number of collisions between oppositely moving cars,
counting each pair that meets separately.

Public examples
car_race_collision(0) → 0
car_race_collision(5) → 25
-/

namespace P041

namespace Spec

-- Ground-truth specification

def precondition
    (x : Nat) : Prop :=
  True
  -- each of x cars from one direction collides
  -- with each of x cars from the other direction

def postcondition
    (x : Nat)
    (h_pre : precondition x)
    (implementation :
      (x : Nat) →
      (h_pre : precondition x) →
      Nat)
    (result : Nat) : Prop :=
  result = x * x

def problem_spec
    (implementation : Nat → Nat)
    (x : Nat) : Prop :=
  ∀ h_pre : precondition x,
    postcondition x h_pre
      (fun x _ => implementation x)
      (implementation x)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (x : Nat) : Nat :=
x * x

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(x : Nat)
: Spec.problem_spec Impl.implementation x
:=
by
  intro h_pre
  rfl

end Proof

end P041
