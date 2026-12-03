import CleverImports

/-
Function: def remove_vowels(string : String) -> String

Remove every occurrence of a, e, i, o, or u, in either case. Keep all other
characters in their original order, including spaces and line breaks.

Public examples
remove_vowels("") → ""
remove_vowels("abcdef\nghijklm") → "bcdf\nghjklm"
remove_vowels("abcdef") → "bcdf"
remove_vowels("aaaaa") → ""
remove_vowels("aaBAA") → "B"
-/

namespace P051

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  let isConsonant (c : Char) : Bool :=
    let vowels := "aeiouAEIOU"
    ¬ vowels.contains c
  -- no restriction on input
  True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      String)
    (result : String) : Prop :=
  let isConsonant (c : Char) : Bool :=
    let vowels := "aeiouAEIOU"
    ¬ vowels.contains c
  -- no restriction on input
  result = (string.toList.filter (fun c => isConsonant c)).asString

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
def implementation (string: String) : String :=
(string.toList.filter (fun c =>
  let vowels := "aeiouAEIOU"
  ¬ vowels.contains c)).asString

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
: Spec.problem_spec Impl.implementation s
:=
by
  intro h_pre
  rfl

end Proof

end P051
