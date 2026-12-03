import CleverImports

/-
Function: def digitSum(string: str) -> Nat

Sum the ASCII codes of all uppercase ASCII letters A through Z in the input.
All other characters contribute zero.

Public examples
digitSum("") → 0
digitSum("abAB") → 131
digitSum("helloE") → 69
-/

namespace P066

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Nat)
    (result : Nat) : Prop :=
  result = string.data.foldl (fun sum c =>
      sum + if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat else 0) 0

def problem_spec
    (implementation : String → Nat)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

def implementation (string : String) : Nat :=
  string.data.foldl (fun sum c =>
    sum + if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat else 0) 0

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:= by
  intro _
  rfl

end Proof

end P066
