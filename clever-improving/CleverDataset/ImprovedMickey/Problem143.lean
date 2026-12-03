import CleverImports

/-
Function: def words_in_sentence(sentence: str) -> str

You are given a string representing a sentence,
the sentence contains some words separated by a space,
and you have to return a string that contains the words from the original sentence,
whose lengths are prime numbers,
the order of the words in the new string should be the same as the original one.
The sentence length must be 1 through 100. The current Improved input
condition requires every character to be an English letter, so it only
covers single-word inputs.
-/

namespace P143

namespace Spec

-- Ground-truth specification

def precondition
    (sentence : String) : Prop :=
  1 ≤ sentence.length ∧
    sentence.length ≤ 100 ∧
    sentence.all Char.isAlpha

def postcondition
    (sentence : String)
    (h_pre : precondition sentence)
    (implementation :
      (sentence : String) →
      (h_pre : precondition sentence) →
      String)
    (result : String) : Prop :=
  result = String.intercalate " " ((sentence.splitOn " ").filter (fun word => Nat.Prime word.length))

def problem_spec
    (implementation : String → String)
    (sentence : String) : Prop :=
  ∀ h_pre : precondition sentence,
    postcondition sentence h_pre
      (fun sentence _ => implementation sentence)
      (implementation sentence)

end Spec

namespace Impl

def implementation (sentence : String) : String :=
  String.intercalate " " ((sentence.splitOn " ").filter (fun word => Nat.Prime word.length))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(sentence : String)
: Spec.problem_spec Impl.implementation sentence := by
  intro _
  rfl

end Proof

end P143
