import CleverImports

/-
Function: def file_name_check(file_name: str) -> str

Create a function which takes a string representing a file's name, and returns
'Yes' if the the file's name is valid, and returns 'No' otherwise.
A file's name is considered to be valid if and only if all the following conditions
are met:
- There should not be more than three digits ('0'-'9') in the file's name.
- The file's name contains exactly one dot '.'
- The substring before the dot should not be empty, and it starts with a letter from
the latin alphapet ('a'-'z' and 'A'-'Z').
- The substring after the dot should be one of these: ['txt', 'exe', 'dll']
-/

namespace P141

namespace Spec

-- Ground-truth specification

def precondition
    (file_name : String) : Prop :=
  True

def postcondition
    (file_name : String)
    (h_pre : precondition file_name)
    (implementation :
      (file_name : String) →
      (h_pre : precondition file_name) →
      String)
    (result : String) : Prop :=
  let valid := (file_name.toList.filter Char.isDigit).length ≤ 3 ∧
    (file_name.toList.filter (· = '.')).length = 1 ∧
    ∃ before after : String,
      file_name = before ++ "." ++ after ∧
      before != "" ∧
      Char.isAlpha (before.get! 0) ∧
      (after = "txt" ∨ after = "exe" ∨ after = "dll")
  (result = "Yes" ↔ valid) ∧
  (result = "No" ↔ ¬valid)

def problem_spec
    (implementation : String → String)
    (file_name : String) : Prop :=
  ∀ h_pre : precondition file_name,
    postcondition file_name h_pre
      (fun file_name _ => implementation file_name)
      (implementation file_name)

end Spec

namespace Impl

-- Ground-truth implementation
def endings : List String := ["txt", "exe", "dll"]

def validName (s : String) : Bool :=
  decide ((s.toList.filter Char.isDigit).length ≤ 3 ∧
    (s.toList.filter (· = '.')).length = 1) &&
  (List.range (s.length + 1)).any (fun i =>
    endings.any (fun after =>
      let before := s.take i
      decide (s = before ++ "." ++ after) &&
      (before != "") && Char.isAlpha (before.get! 0)))

def implementation (file_name : String) : String :=
  if validName file_name then "Yes" else "No"

lemma take_prefix (before after : String) :
    (before ++ "." ++ after).take before.length = before := by
  apply String.ext
  simp [String.take_eq, List.take_append, ← String.length_data]

lemma validName_iff (s : String) :
    validName s ↔
      (s.toList.filter Char.isDigit).length ≤ 3 ∧
      (s.toList.filter (· = '.')).length = 1 ∧
      ∃ before after : String,
        s = before ++ "." ++ after ∧ before != "" ∧
        Char.isAlpha (before.get! 0) ∧
        (after = "txt" ∨ after = "exe" ∨ after = "dll") := by
  simp only [validName, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hd, hp⟩, i, hi, after, ha, ⟨⟨he, hb⟩, hc⟩⟩
    exact ⟨hd, hp, s.take i, after, he, hb, hc, by simpa [endings] using ha⟩
  · rintro ⟨hd, hp, before, after, he, hb, hc, ha⟩
    refine ⟨⟨hd, hp⟩, before.length, ?_, after, ?_, ?_⟩
    · rw [he]; simp; omega
    · simpa [endings] using ha
    · rw [he, take_prefix]
      exact ⟨⟨rfl, hb⟩, hc⟩

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(file_name : String)
: Spec.problem_spec Impl.implementation file_name := by
  intro _
  unfold Spec.postcondition implementation
  rw [← validName_iff]
  by_cases h : validName file_name = true <;> simp [h]

end Proof

end P141
