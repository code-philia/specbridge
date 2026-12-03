import CleverImports

/-
Function: def reverse_delete(s : str, c : str) -> (str, bool)

We are given two strings s and c, you have to deleted all the characters in s that are equal to any character in c
then check if the result string is palindrome.
A string is called palindrome if it reads the same backward as forward.
You should return a tuple containing the result string and True/False for the check.
-- Note: We assume the deletions preserve the order of the remaining characters.
-/

namespace P112

namespace Spec

-- Ground-truth specification

def precondition
    (s : String)
    (c : String) : Prop :=
  True

def postcondition
    (s : String)
    (c : String)
    (h_pre : precondition s c)
    (implementation :
      (s : String) →
      (c : String) →
      (h_pre : precondition s c) →
      String × Bool)
    (result : String × Bool) : Prop :=
  result.1 = String.mk (s.data.filter (fun ch => ch ∉ c.data)) ∧
    result.2 = decide (List.Palindrome result.1.data)

def problem_spec
    (implementation : String → String → String × Bool)
    (s : String)
    (c : String) : Prop :=
  ∀ h_pre : precondition s c,
    postcondition s c h_pre
      (fun s c _ => implementation s c)
      (implementation s c)

end Spec

namespace Impl

def implementation (s: String) (c: String) : String × Bool :=
  let result_str := String.mk (s.data.filter (fun ch => ch ∉ c.data))
  (result_str, decide (List.Palindrome result_str.data))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s c: String)
: Spec.problem_spec Impl.implementation s c
:= by
  intro _
  exact ⟨rfl, rfl⟩

end Proof

end P112
