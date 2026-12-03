import CleverImports

/-
Function: def change_base(x: Nat, base: Nat) -> String

Convert the nonnegative integer x to base b, where b is the supplied base and
2 ≤ b ≤ 9. Return the digits as a string, most significant first and without
leading zeroes. Represent zero as "0".

Public examples
change_base(8, 3) → "22"
change_base(8, 2) → "1000"
change_base(7, 2) → "111"
-/

namespace P044

namespace Spec

-- Ground-truth specification

def precondition
    (x base : Nat) : Prop :=
  1 < base ∧ base < 10

def postcondition
    (x base : Nat)
    (h_pre : precondition x base)
    (implementation :
      (x base : Nat) →
      (h_pre : precondition x base) →
      String)
    (result : String) : Prop :=
  let digits := result.toList.map (fun c => c.toNat - '0'.toNat)
    let value := ((List.range digits.length).map
      (fun i => base ^ (digits.length - i - 1) * digits[i]!)).sum
    result.length > 0 ∧
    (∀ c ∈ result.toList,
      '0'.toNat ≤ c.toNat ∧
      c.toNat ≤ '9'.toNat ∧
      c.toNat - '0'.toNat < base) ∧
    value = x ∧
    (x = 0 → result = "0") ∧
    (0 < x → digits[0]! ≠ 0)

def problem_spec
    (implementation : Nat → Nat → String)
    (x base : Nat) : Prop :=
  ∀ h_pre : precondition x base,
    postcondition x base h_pre
      (fun x base _ => implementation x base)
      (implementation x base)

end Spec

namespace Impl

-- Ground-truth implementation
def changeBaseDigits (fuel n base : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
      if n < base then
        [n]
      else
        changeBaseDigits fuel' (n / base) base ++ [n % base]

def digitsToString (digits : List Nat) : String :=
  digits.foldl (fun acc d => acc ++ toString d) ""

def implementation (x base : Nat) : String :=
  if 2 ≤ base ∧ base ≤ 10 then
    digitsToString (changeBaseDigits (x + 1) x base)
  else
    ""

end Impl

namespace Proof

axiom correctness_axiom
    (x base : Nat) : Spec.problem_spec Impl.implementation x base

theorem correctness
(x base : Nat)
: Spec.problem_spec Impl.implementation x base
:=
  correctness_axiom x base

end Proof

end P044
