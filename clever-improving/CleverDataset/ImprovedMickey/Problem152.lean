import CleverImports

/-
Function: def compare(scores: List float, guesses: List float) -> List [float]

I think we all remember that feeling when the result of some long-awaited
event is finally known. The feelings and thoughts you have at that moment are
definitely worth noting down and comparing.
Your task is to determine if a person correctly guessed the results of a number of matches.
You are given two arrays of scores and guesses of equal length, where each index shows a match.
Return an array of the same length denoting how far off each guess was. If they have guessed correctly,
the value is 0, and if not, the value is the absolute difference between the guess and the score.
-/

namespace P152

namespace Spec

-- Ground-truth specification

def precondition
    (scores : List Rat)
    (guesses : List Rat) : Prop :=
  scores.length = guesses.length

def postcondition
    (scores : List Rat)
    (guesses : List Rat)
    (h_pre : precondition scores guesses)
    (implementation :
      (scores : List Rat) →
      (guesses : List Rat) →
      (h_pre : precondition scores guesses) →
      List Rat)
    (result : List Rat) : Prop :=
  result.length = scores.length ∧
    ∀ i, i < scores.length →
      if scores[i]! > guesses[i]! then
        result[i]! + guesses[i]! = scores[i]!
      else
        result[i]! + scores[i]! = guesses[i]!

def problem_spec
    (implementation : List Rat → List Rat → List Rat)
    (scores : List Rat)
    (guesses : List Rat) : Prop :=
  ∀ h_pre : precondition scores guesses,
    postcondition scores guesses h_pre
      (fun scores guesses _ => implementation scores guesses)
      (implementation scores guesses)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (scores guesses : List Rat) : List Rat :=
  (List.range scores.length).map (fun i =>
    if scores[i]! > guesses[i]! then scores[i]! - guesses[i]!
    else guesses[i]! - scores[i]!)

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(scores guesses: List Rat)
: Spec.problem_spec Impl.implementation scores guesses := by
  intro _
  unfold Spec.postcondition implementation
  refine ⟨by simp, ?_⟩
  intro i hi
  have hlen : i < ((List.range scores.length).map (fun j =>
      if scores[j]! > guesses[j]! then scores[j]! - guesses[j]!
      else guesses[j]! - scores[j]!)).length := by simpa using hi
  have he := getElem!_pos ((List.range scores.length).map (fun j =>
      if scores[j]! > guesses[j]! then scores[j]! - guesses[j]!
      else guesses[j]! - scores[j]!)) i hlen
  simp only [List.getElem_map, List.getElem_range] at he
  rw [he]
  split_ifs <;> ring

end Proof

end P152
