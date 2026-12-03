import CleverImports

/-
Function: def match_parens(l : list[str]) -> str

You are given a list of two strings, both strings consist of open
parentheses '(' or close parentheses ')' only.
Your job is to check if it is possible to concatenate the two strings in
some order, that the resulting string will be good.
A string S is considered to be good if and only if all parentheses in S
are balanced. For example: the string '(())()' is good, while the string
'())' is not.
Return 'Yes' if there's a way to make a good string, and return 'No' otherwise.
-/

namespace P119

def match_parens_balanced_aux : List Char → Nat → Bool
  | [], depth => depth == 0
  | '(' :: cs, depth => match_parens_balanced_aux cs (depth + 1)
  | ')' :: _, 0 => false
  | ')' :: cs, depth + 1 => match_parens_balanced_aux cs depth
  | _ :: _, _ => false

def match_parens_balanced (s : String) : Prop :=
  match_parens_balanced_aux s.data 0 = true

namespace Spec

-- Ground-truth specification

def precondition
    (l : List String) : Prop :=
  l.length = 2 ∧
    ∀ s ∈ l, ∀ c ∈ s.data, c = '(' ∨ c = ')'

def postcondition
    (l : List String)
    (h_pre : precondition l)
    (implementation :
      (l : List String) →
      (h_pre : precondition l) →
      String)
    (result : String) : Prop :=
  let possible :=
    match_parens_balanced (l[0]! ++ l[1]!) ∨
    match_parens_balanced (l[1]! ++ l[0]!)
  (possible → result = "Yes") ∧
  (¬ possible → result = "No")

def problem_spec
    (implementation : List String → String)
    (l : List String) : Prop :=
  ∀ h_pre : precondition l,
    postcondition l h_pre
      (fun l _ => implementation l)
      (implementation l)

end Spec

namespace Impl

def implementation (l : List String) : String :=
  if match_parens_balanced_aux (l[0]! ++ l[1]!).data 0 ||
      match_parens_balanced_aux (l[1]! ++ l[0]!).data 0 then "Yes" else "No"

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(l: List String)
: Spec.problem_spec Impl.implementation l
:= by
  intro _
  simp only [Spec.postcondition, match_parens_balanced, implementation, Bool.or_eq_true]
  split_ifs <;> simp_all

end Proof

end P119
