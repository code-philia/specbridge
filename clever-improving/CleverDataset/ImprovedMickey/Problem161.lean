import CleverImports

/-
Function: def solve(string : String) -> String

You are given a string s.
If the string contains an English letter, swap the case of every English
letter and keep all other characters unchanged. Otherwise reverse the
string.
The function should return the resulted string.
-/

namespace P161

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
      String)
    (result : String) : Prop :=
  result.length = string.length ∧
  result.toList =
    if string.toList.all (fun c => !c.isAlpha) then
      string.toList.reverse
    else
      string.toList.map
        (fun c => if c.isLower then c.toUpper else if c.isUpper then c.toLower else c)

def problem_spec
    (implementation : String → String)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (s: String) : String :=
let chars := s.toList
if chars.all (fun c => ! c.isAlpha) then
  chars.reverse.asString
else
  (chars.map (fun c => if c.isLower then c.toUpper else if c.isUpper then c.toLower else c)).asString

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s := by
  intro _
  unfold Spec.postcondition implementation
  dsimp only
  by_cases h : (s.toList.all (fun c => !c.isAlpha)) = true
  · rw [if_pos h, if_pos h]
    exact ⟨by simp, rfl⟩
  · rw [if_neg h, if_neg h]
    exact ⟨by simp, rfl⟩

end Proof

end P161
