import CleverImports

/-
Function: def select_words(s : str, n : int) -> list[str]

Given a string s and a natural number n, you have been tasked to implement
a function that returns a list of all words from string s that contain exactly
n consonants, in order these words appear in the string s.
If the string s is empty then the function should return an empty list.
The input contains only English letters and literal spaces. For a non-empty
input, split at each space, retaining any empty fields. An empty field has
zero consonants. The vowels are A, E, I, O and U in either case.
-/

namespace P117

namespace Spec

-- Ground-truth specification

def precondition
    (s : String)
    (n : Nat) : Prop :=
  s.all (fun c => c = ' ' ∨ c.isAlpha)

def postcondition
    (s : String)
    (n : Nat)
    (h_pre : precondition s n)
    (implementation :
      (s : String) →
      (n : Nat) →
      (h_pre : precondition s n) →
      List String)
    (result : List String) : Prop :=
  let is_consonant (c : Char) :=
      c ∉ ['a', 'e', 'i', 'o', 'u'] ∧
      c ∉ ['A', 'E', 'I', 'O', 'U'] ∧
      c.isAlpha
    let words := s.splitOn " "
    result = if s.length = 0 then [] else
      words.filter (fun word =>
        (word.data.filter is_consonant).length = n)

def problem_spec
    (implementation : String → Nat → List String)
    (s : String)
    (n : Nat) : Prop :=
  ∀ h_pre : precondition s n,
    postcondition s n h_pre
      (fun s n _ => implementation s n)
      (implementation s n)

end Spec

namespace Impl

def implementation (s : String) (n : Nat) : List String :=
  if s.length = 0 then [] else
    (s.splitOn " ").filter (fun word =>
      (word.data.filter (fun c =>
        c ∉ ['a', 'e', 'i', 'o', 'u'] ∧
        c ∉ ['A', 'E', 'I', 'O', 'U'] ∧ c.isAlpha)).length = n)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(s: String)
(n: Nat)
: Spec.problem_spec Impl.implementation s n
:= by
  intro _
  rfl

end Proof

end P117
