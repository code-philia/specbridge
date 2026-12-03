import CleverImports

/-
Function: def is_palindrome(string: str) -> Bool

Return True exactly when the string reads the same forwards and backwards.
Compare characters as written, including case and punctuation.

Public examples
is_palindrome("") → True
is_palindrome("aba") → True
is_palindrome("aaaaa") → True
is_palindrome("zbcd") → False
-/

namespace P048

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  -- spec
  True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      Bool)
    (result : Bool) : Prop :=
  -- spec
  result ↔ is_palindrome string

def problem_spec
    (implementation : String → Bool)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String) : Bool :=
is_palindrome string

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

end P048
