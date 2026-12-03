import CleverImports

/-
Function: def check_dict_case(s : dict[str, str]) -> bool

Return true for a non-empty dictionary if all keys are unchanged by
converting them to lowercase or all keys are unchanged by converting them
to uppercase. Case conversion affects English letters. Only the keys matter.
Return false for an empty dictionary.
-/

namespace P095

namespace Spec

-- Ground-truth specification

def precondition
    (D : Std.HashMap String String) : Prop :=
  True

def postcondition
    (D : Std.HashMap String String)
    (h_pre : precondition D)
    (implementation :
      (D : Std.HashMap String String) →
      (h_pre : precondition D) →
      Bool)
    (result : Bool) : Prop :=
  match D.isEmpty with
    | true => result = false
    | false =>
      let keys := D.keys
      let all_lower := keys.all (fun s => s.toLower = s)
      let all_upper := keys.all (fun s => s.toUpper = s)
      result = true ↔ all_lower || all_upper

def problem_spec
    (implementation : Std.HashMap String String → Bool)
    (D : Std.HashMap String String) : Prop :=
  ∀ h_pre : precondition D,
    postcondition D h_pre
      (fun D _ => implementation D)
      (implementation D)

end Spec

namespace Impl

def implementation (D: Std.HashMap String String) : Bool :=
  if D.isEmpty then
    false
  else
    let keys := D.keys
    let all_lower := keys.all (fun s => s.toLower = s)
    let all_upper := keys.all (fun s => s.toUpper = s)
    all_lower || all_upper

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(D: Std.HashMap String String)
: Spec.problem_spec Impl.implementation D
:= by
  intro _
  unfold Spec.postcondition implementation
  cases h : D.isEmpty <;> simp [h]

end Proof

end P095
