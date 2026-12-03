import CleverImports

/-
Function: def how_many_times(string: str, substring: str) -> int

Find how many times a given substring can be found in the original string. Count overlapping cases.
An empty substring matches at every character boundary, including both ends, so the result
is the length of the original string plus one.
-/

namespace P018

namespace Spec

-- Ground-truth specification

def precondition
    (string substring : String) : Prop :=
  True

def postcondition
    (string substring : String)
    (h_pre : precondition string substring)
    (implementation :
      (string substring : String) →
      (h_pre : precondition string substring) →
      Nat)
    (result : Nat) : Prop :=
  if substring.length = 0 then
      result = string.length + 1
    else
      result =
        (List.filter
          (fun i : Nat =>
            (string.drop i).take substring.length = substring)
          (List.range (string.length - substring.length + 1))).length

def problem_spec
    (implementation : String → String → Nat)
    (string substring : String) : Prop :=
  ∀ h_pre : precondition string substring,
    postcondition string substring h_pre
      (fun string substring _ => implementation string substring)
      (implementation string substring)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String) (substring: String) : Nat :=
  if substring.length = 0 then string.length + 1
  else
    ((List.range (string.length - substring.length + 1)).filter
      (fun i => (string.drop i).take substring.length = substring)).length

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
(substring: String)
: Spec.problem_spec Impl.implementation string substring
:=
by
  intro h_pre
  dsimp [Spec.postcondition, Impl.implementation]
  split_ifs <;> rfl

end Proof

end P018
