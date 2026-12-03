import CleverImports

/-
Function: def bf(planet1: str, planet2: str) -> List[str]

There are eight planets in our solar system: the closest to the Sun
is Mercury, the next one is Venus, then Earth, Mars, Jupiter, Saturn,
Uranus, Neptune.
Write a function that takes two planet names as strings planet1 and planet2.
Return a list of the planets strictly between the two given orbits,
ordered from closest to farthest from the Sun. Planet names must match
the spellings above exactly. Return an empty list if either name is
invalid or the two names are equal.
-/

namespace P148

namespace Spec

-- Ground-truth specification

def precondition
    (planet1 : String)
    (planet2 : String) : Prop :=
  True

def postcondition
    (planet1 : String)
    (planet2 : String)
    (h_pre : precondition planet1 planet2)
    (implementation :
      (planet1 : String) →
      (planet2 : String) →
      (h_pre : precondition planet1 planet2) →
      List String)
    (result : List String) : Prop :=
  let planets : List String :=
      ["Mercury", "Venus", "Earth", "Mars", "Jupiter", "Saturn", "Uranus", "Neptune"]
    if planet1 ∉ planets ∨ planet2 ∉ planets then
      result = []
    else
      let index1 := planets.idxOf planet1
      let index2 := planets.idxOf planet2
      let minIdx := if index1 < index2 then index1 else index2
      let maxIdx := if index1 < index2 then index2 else index1
      (∀ str ∈ result, str ∈ planets) ∧
        (∀ planet ∈ planets,
          planet ∈ result ↔
            planets.idxOf planet < maxIdx ∧
            minIdx < planets.idxOf planet) ∧
        result.Sorted (fun a b => planets.idxOf a < planets.idxOf b)

def problem_spec
    (implementation : String → String → List String)
    (planet1 : String)
    (planet2 : String) : Prop :=
  ∀ h_pre : precondition planet1 planet2,
    postcondition planet1 planet2 h_pre
      (fun planet1 planet2 _ => implementation planet1 planet2)
      (implementation planet1 planet2)

end Spec

namespace Impl

-- Ground-truth implementation
def planets : List String :=
  ["Mercury", "Venus", "Earth", "Mars", "Jupiter", "Saturn", "Uranus", "Neptune"]

def implementation (planet1 planet2 : String) : List String :=
  if planet1 ∉ planets ∨ planet2 ∉ planets then [] else
    let i := planets.idxOf planet1
    let j := planets.idxOf planet2
    planets.filter (fun p =>
      (if i < j then i else j) < planets.idxOf p ∧
      planets.idxOf p < (if i < j then j else i))

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(planet1: String)
(planet2: String)
: Spec.problem_spec Impl.implementation planet1 planet2 := by
  intro _
  unfold Spec.postcondition
  rw [← show planets = ["Mercury", "Venus", "Earth", "Mars", "Jupiter", "Saturn", "Uranus", "Neptune"] from rfl]
  dsimp only
  unfold implementation
  by_cases h : planet1 ∉ planets ∨ planet2 ∉ planets
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact (List.mem_filter.mp hp).1
    · intro p hp
      simp only [List.mem_filter, decide_eq_true_eq]
      tauto
    · have hs : planets.Pairwise (fun a b => planets.idxOf a < planets.idxOf b) := by decide
      exact hs.filter _

end Proof

end P148
