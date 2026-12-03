import CleverImports

/-
Function: def words_string(s: string) -> List[string]

You will be given a string of words separated by commas or spaces. Your task is
to split the string on commas and literal spaces and return the non-empty
words in their original order.
-/

namespace P101

namespace Spec

-- Ground-truth specification

def precondition
    (s : String) : Prop :=
  True

def postcondition
    (s : String)
    (h_pre : precondition s)
    (implementation :
      (s : String) →
      (h_pre : precondition s) →
      List String)
    (result : List String) : Prop :=
  result = (s.split (fun c => c = ',' ∨ c = ' ')).filter (fun word => word ≠ "")

def problem_spec
    (implementation : String → List String)
    (s : String) : Prop :=
  ∀ h_pre : precondition s,
    postcondition s h_pre
      (fun s _ => implementation s)
      (implementation s)

end Spec

namespace Impl

def implementation (s : String) : List String :=
  (s.split (fun c => c = ',' ∨ c = ' ')).filter (fun word => word ≠ "")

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

end P101
