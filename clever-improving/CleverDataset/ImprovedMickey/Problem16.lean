import CleverImports

/-
Function: def count_distinct_characters(string: str) -> int

Count the distinct characters after folding ASCII uppercase letters to lowercase.
All other characters are counted as written.

Public examples
count_distinct_characters("xyzXYZ") → 3
count_distinct_characters("Jerry") → 4
-/

namespace P016

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  -- spec
  True   -- 输入任意字符串均可

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Nat)
    (result : Nat) : Prop :=
  -- spec
  result = ((string.toList.map Char.toLower).toFinset).card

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
def implementation (string: String) : Nat :=
let char_set := string.toLower.toList.toFinset
char_set.card

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string
:=
by
  intro h_pre
  simp [Spec.postcondition, Impl.implementation, String.toLower, String.map_eq]

end Proof

end P016
