import CleverImports

/-
Function: def strlen(string: str) -> int

Return length of given string

Public examples
strlen("") → 0
strlen("abc") → 3
-/

namespace P023

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  -- precondition
  True
  -- postcondition

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Nat)
    (result : Nat) : Prop :=
  -- precondition
  result = string.length

def problem_spec
    (implementation : String → Nat)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String): Nat :=
string.length

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string
:=
by
  intro h_pre
  rfl

end Proof

end P023
