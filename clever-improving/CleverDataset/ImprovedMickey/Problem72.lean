import CleverImports

/-
Function: def will_it_fly(q: List[int], w: int) -> bool

Write a function that returns True if the object q will fly, and False otherwise.
The object q will fly if it's balanced (it is a palindromic list) and the sum of its elements is
less than or equal the maximum possible weight w.

Public examples
will_it_fly([1, 2], 5) → False
will_it_fly([3, 2, 3], 1) → False
will_it_fly([3, 2, 3], 9) → True
will_it_fly([3], 5) → True
-/

namespace P072

namespace Spec

-- Ground-truth specification

def precondition
    (q : List Int)
    (w : Int) : Prop :=
  True

def postcondition
    (q : List Int)
    (w : Int)
    (h_pre : precondition q w)
    (implementation :
      (q : List Int) →
      (w : Int) →
      (h_pre : precondition q w) →
      Bool)
    (result : Bool) : Prop :=
  (result = true) ↔ (List.Palindrome q ∧ List.sum q ≤ w)

def problem_spec
    (implementation : List Int → Int → Bool)
    (q : List Int)
    (w : Int) : Prop :=
  ∀ h_pre : precondition q w,
    postcondition q w h_pre
      (fun q w _ => implementation q w)
      (implementation q w)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (q: List Int) (w: Int) : Bool :=
(List.Palindrome q) ∧ (List.sum q ≤ w)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(q: List Int) (w: Int)
: Spec.problem_spec Impl.implementation q w
:= by
  intro _
  simp [Spec.postcondition, implementation]

end Proof

end P072
