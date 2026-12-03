import CleverImports

/-
Function: def fruit_distribution(string: str, Nat n) -> Nat

The basket contains only apples, oranges, and mangoes. The string gives the
apple and orange counts in the format "A apples and B oranges", with A and B
written as nonnegative decimal integers and single spaces between fields.
Given the total fruit count n, return the remaining count of mangoes.

Public examples
fruit_distribution("5 apples and 6 oranges", 19) → 8
fruit_distribution("0 apples and 1 oranges", 3) → 2
fruit_distribution("2 apples and 3 oranges", 100) → 95
fruit_distribution("100 apples and 1 oranges", 120) → 19
-/

namespace P067

def parse_fruit_counts (string : String) : Nat × Nat :=
  match string.splitOn " " with
  | x :: "apples" :: "and" :: y :: "oranges" :: [] => (x.toNat!, y.toNat!)
  | _ => (0, 0)

namespace Spec

-- Ground-truth specification

def precondition
    (string : String)
    (n : Nat) : Prop :=
  True

def postcondition
    (string : String)
    (n : Nat)
    (h_pre : precondition string n)
    (implementation :
      (string : String) →
      (n : Nat) →
      (h_pre : precondition string n) →
      Nat)
    (result : Nat) : Prop :=
  let counts := parse_fruit_counts string
  result = n - (counts.1 + counts.2)

def problem_spec
    (implementation : String → Nat → Nat)
    (string : String)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition string n,
    postcondition string n h_pre
      (fun string n _ => implementation string n)
      (implementation string n)

end Spec

namespace Impl

def implementation (string: String) (n: Nat) : Nat :=
let counts := parse_fruit_counts string
n - (counts.1 + counts.2)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String) (n : Nat)
: Spec.problem_spec Impl.implementation s n
:= by
  intro _
  rfl

end Proof

end P067
