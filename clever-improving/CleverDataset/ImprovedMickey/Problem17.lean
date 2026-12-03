import CleverImports

/-
Function: def parse_music(music_string: str) -> List[int]

Parse one or more ASCII note tokens separated by single spaces, with no leading or trailing spaces.
Return one beat count per token in input order. 'o' is a whole note (4 beats), 'o|' is a half note
(2 beats), and '.|' is a quarter note (1 beat).
-/

namespace P017

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  let note_map := fun
    | "o"  => 4
    | "o|" => 2
    | ".|" => 1
    | _    => 0
  ∀ token ∈ string.splitOn " ", token = "o" ∨ token = "o|" ∨ token = ".|"

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      List Nat)
    (result : List Nat) : Prop :=
  let note_map := fun
    | "o"  => 4
    | "o|" => 2
    | ".|" => 1
    | _    => 0
  let tokens := string.splitOn " "
  result.length = tokens.length ∧
  ∀ i, i < result.length →
    result.get! i = note_map (tokens.get! i)

def problem_spec
    (implementation : String → List Nat)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String) : List Nat :=
(string.splitOn " ").map (fun
  | "o" => 4
  | "o|" => 2
  | ".|" => 1
  | _ => 0)

end Impl

namespace Proof

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string
:=
by
  intro h_pre
  dsimp [Spec.postcondition, Impl.implementation]
  constructor
  · simp
  · intro i hi
    simp only [List.length_map] at hi
    rw [List.get!_eq_getElem!, List.get!_eq_getElem!,
      getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi]
    simp only [List.getElem_map]

end Proof

end P017
