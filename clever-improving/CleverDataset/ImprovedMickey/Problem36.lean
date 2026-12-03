import CleverImports

/-
Function: def fizz_buzz(n: int)

Count every occurrence of the digit 7 in the decimal representations of the
nonnegative integers strictly below n that are divisible by 11 or 13. Count each
qualifying integer once, even if both divisibility tests hold.

Public examples
fizz_buzz(50) → 0
fizz_buzz(78) → 2
fizz_buzz(79) → 3
-/

namespace P036

namespace Spec

-- Ground-truth specification

def precondition
    (n : Nat) : Prop :=
  -- no input restriction
  True
  -- count digit 7 among numbers divisible by 11 or 13

def postcondition
    (n : Nat)
    (h_pre : precondition n)
    (implementation :
      (n : Nat) →
      (h_pre : precondition n) →
      Nat)
    (result : Nat) : Prop :=
  -- no input restriction
  result =
      ((List.range n).filter
        (λ x => x % 11 = 0 ∨ x % 13 = 0)).foldl
        (fun acc x =>
          acc +
          ((Nat.repr x).toList.filter
            (λ c => c = '7')).length)
        0

def problem_spec
    (implementation : Nat → Nat)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition n,
    postcondition n h_pre
      (fun n _ => implementation n)
      (implementation n)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (n: Nat) : Nat :=
((List.range n).filter
  (λ x => x % 11 = 0 ∨ x % 13 = 0)).foldl
  (fun acc x =>
    acc +
    ((Nat.repr x).toList.filter
      (λ c => c = '7')).length)
  0

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(n: Nat)
: Spec.problem_spec Impl.implementation n
:=
by
  intro h_pre
  rfl

end Proof

end P036
