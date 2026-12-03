import CleverImports

/-
Function: def encrypt(str : str) -> str

Create a function encrypt that takes a string as an argument and
returns a string encrypted with the alphabet being rotated.
Shift each lowercase English letter forward four places, wrapping around
from z to a. Leave all other characters unchanged.
-/

namespace P089

namespace Spec

-- Ground-truth specification

def precondition
    (str : String) : Prop :=
  True

def postcondition
    (str : String)
    (h_pre : precondition str)
    (implementation :
      (str : String) →
      (h_pre : precondition str) →
      String)
    (result : String) : Prop :=
  result = (str.data.map (fun c =>
    if c.isLower then Char.ofNat ((c.toNat - 97 + 4) % 26 + 97) else c)).asString

def problem_spec
    (implementation : String → String)
    (str : String) : Prop :=
  ∀ h_pre : precondition str,
    postcondition str h_pre
      (fun str _ => implementation str)
      (implementation str)

end Spec

namespace Impl

def implementation (str : String) : String :=
  (str.data.map (fun c =>
    if c.isLower then Char.ofNat ((c.toNat - 97 + 4) % 26 + 97) else c)).asString

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(str: String)
: Spec.problem_spec Impl.implementation str
:= by
  intro _
  rfl

end Proof

end P089
