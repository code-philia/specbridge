import CleverImports

/-
Function: def filter_by_prefix(strings: List[str], prefix: str) -> List[str]

Keep every string that starts with the given prefix, in input order and with
duplicates preserved.

Public examples
filter_by_prefix([], "a") → []
filter_by_prefix(["abc", "bcd", "cde", "array"], "a") → ["abc", "array"]
-/

namespace P029

namespace Spec

-- Ground-truth specification

def precondition
    (strings : List String)
    (pref : String) : Prop :=
  True

def postcondition
    (strings : List String)
    (pref : String)
    (h_pre : precondition strings pref)
    (implementation :
      (strings : List String) →
      (pref : String) →
      (h_pre : precondition strings pref) →
      List String)
    (result : List String) : Prop :=
  result = strings.filter (fun s => s.startsWith pref)

def problem_spec
    (implementation : List String → String → List String)
    (strings : List String)
    (pref : String) : Prop :=
  ∀ h_pre : precondition strings pref,
    postcondition strings pref h_pre
      (fun strings pref _ => implementation strings pref)
      (implementation strings pref)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (strings: List String) (pref: String) : List String :=
strings.filter (λ s => s.startsWith pref)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(strings: List String)
(pref: String)
: Spec.problem_spec Impl.implementation strings pref
:=
by
  intro h_pre
  rfl

end Proof

end P029
