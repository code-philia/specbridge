import CleverImports

/-
Function: def Strongest_Extension(class_name: String, extensions: List[String]) -> String

You will be given the name of a class (a string) and a list of extensions.
The extensions are to be used to load additional classes to the class. The
strength of the extension is as follows: Let CAP be the number of the uppercase
letters in the extension's name, and let SM be the number of lowercase letters
in the extension's name, the strength is CAP minus SM. Count English letters. The class name and
each extension name are non-empty, and there is at least one extension.
You should find the strongest extension and return a string in this
format: ClassName.StrongestExtensionName.
If there are two or more extensions with the same strength, you should
choose the one that comes first in the list.
For example, if you are given "Slices" as the class and a list of the
extensions: ['SErviNGSliCes', 'Cheese', 'StuFfed'] then you should
return 'Slices.SErviNGSliCes' since 'SErviNGSliCes' is the strongest extension
(its strength is -1).
-/

namespace P153

def Strongest_Extension_strength (extension : String) : Int :=
  let cap := (extension.toList.filter (fun c => c.isUpper)).length
  let sm := (extension.toList.filter (fun c => c.isLower)).length
  (Int.ofNat cap) - (Int.ofNat sm)

namespace Spec

-- Ground-truth specification

def precondition
    (class_name : String)
    (extensions : List String) : Prop :=
  0 < class_name.length ∧
    0 < extensions.length ∧
    extensions.all (fun extension => 0 < extension.length)

def postcondition
    (class_name : String)
    (extensions : List String)
    (h_pre : precondition class_name extensions)
    (implementation :
      (class_name : String) →
      (extensions : List String) →
      (h_pre : precondition class_name extensions) →
      String)
    (result : String) : Prop :=
  ∃ j : Nat,
      j < extensions.length ∧
      result = class_name ++ "." ++ extensions[j]! ∧
      (∀ i : Nat, i < extensions.length →
        Strongest_Extension_strength extensions[i]! ≤
          Strongest_Extension_strength extensions[j]!) ∧
      (∀ i : Nat, i < j →
        Strongest_Extension_strength extensions[i]! <
          Strongest_Extension_strength extensions[j]!)

def problem_spec
    (implementation : String → List String → String)
    (class_name : String)
    (extensions : List String) : Prop :=
  ∀ h_pre : precondition class_name extensions,
    postcondition class_name extensions h_pre
      (fun class_name extensions _ => implementation class_name extensions)
      (implementation class_name extensions)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (class_name: String) (extensions: List String) : String :=
let strength (extension: String) : Int :=
  let cap := (extension.toList.filter (fun c => c.isUpper)).length;
  let sm := (extension.toList.filter (fun c => c.isLower)).length;
  (Int.ofNat cap) - (Int.ofNat sm);
let strongest :=
  match extensions with
  | [] => ""
  | first :: rest =>
      rest.foldl
        (fun best extension =>
          if strength best < strength extension then extension else best)
        first;
class_name ++ "." ++ strongest

-- Helper: strength function used in proofs
private def myStrength (extension: String) : Int :=
  let cap := (extension.toList.filter (fun c => c.isUpper)).length;
  let sm := (extension.toList.filter (fun c => c.isLower)).length;
  (Int.ofNat cap) - (Int.ofNat sm)

-- The foldl result has maximum strength among all elements
private lemma foldl_max_strength (first : String) (rest : List String) :
    ∀ x ∈ (first :: rest), myStrength x ≤ myStrength (rest.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) first) := by
  induction rest generalizing first with
  | nil => simp [List.foldl]
  | cons hd tl ih =>
    simp only [List.foldl]
    by_cases hlt : myStrength first < myStrength hd
    · simp only [hlt, ite_true]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hxt
      · have h1 : myStrength hd ≤ myStrength (tl.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) hd) := by
          apply ih; exact List.mem_cons_self
        linarith
      · apply ih; exact List.mem_cons_self
      · apply ih; exact List.mem_cons_of_mem _ hxt
    · simp only [hlt, ite_false]
      push_neg at hlt
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hxt
      · apply ih; exact List.mem_cons_self
      · have h1 : myStrength first ≤ myStrength (tl.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) first) := by
          apply ih; exact List.mem_cons_self
        linarith
      · apply ih; exact List.mem_cons_of_mem _ hxt

-- The foldl result is at some index j, and all elements before j have strictly smaller strength
private lemma foldl_first_occurrence (first : String) (rest : List String) :
    ∃ j, j < (first :: rest).length ∧
      (first :: rest)[j]! = rest.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) first ∧
      ∀ i < j, myStrength ((first :: rest)[i]!) < myStrength (rest.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) first) := by
  induction rest generalizing first with
  | nil =>
    exact ⟨0, by simp, by simp, by simp⟩
  | cons hd tl ih =>
    simp only [List.foldl]
    by_cases hlt : myStrength first < myStrength hd
    · simp only [hlt, ite_true]
      obtain ⟨j, hj_lt, hj_eq, hj_strict⟩ := ih hd
      refine ⟨j + 1, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at *; omega
      · simp only [List.getElem!_cons_succ]; exact hj_eq
      · intro i hi
        rcases i with _ | i
        · simp only [List.getElem!_cons_zero]
          have h1 : myStrength hd ≤ myStrength (tl.foldl (fun best ext => if myStrength best < myStrength ext then ext else best) hd) := by
            apply foldl_max_strength; exact List.mem_cons_self
          linarith
        · simp only [List.getElem!_cons_succ]
          exact hj_strict i (by omega)
    · simp only [hlt, ite_false]
      push_neg at hlt
      obtain ⟨j, hj_lt, hj_eq, hj_strict⟩ := ih first
      rcases j with _ | j
      · simp only [List.getElem!_cons_zero] at hj_eq
        refine ⟨0, by simp, ?_, by simp⟩
        simp only [List.getElem!_cons_zero]; exact hj_eq
      · simp only [List.getElem!_cons_succ] at hj_eq
        simp only [List.length_cons] at hj_lt
        refine ⟨j + 2, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.getElem!_cons_succ]; exact hj_eq
        · intro i hi
          rcases i with _ | i
          · simp only [List.getElem!_cons_zero]
            have h0 := hj_strict 0 (by omega)
            simp only [List.getElem!_cons_zero] at h0
            exact h0
          · rcases i with _ | i
            · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]
              have h0 := hj_strict 0 (by omega)
              simp only [List.getElem!_cons_zero] at h0
              linarith
            · simp only [List.getElem!_cons_succ]
              have := hj_strict (i + 1) (by omega)
              simp only [List.getElem!_cons_succ] at this
              exact this

-- The inline strength expression equals myStrength
private lemma inline_strength_eq (s : String) :
    Int.ofNat (List.filter (fun c => c.isUpper) s.toList).length -
    Int.ofNat (List.filter (fun c => c.isLower) s.toList).length = myStrength s := by
  simp [myStrength]

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(class_name: String)
(extensions: List String)
: Spec.problem_spec Impl.implementation class_name extensions := by
  intro h_pre
  rcases h_pre with ⟨_, hlen, _⟩
  unfold Spec.postcondition
  cases extensions with
  | nil => simp at hlen
  | cons first rest =>
    obtain ⟨j, hj, heq, hstrict⟩ := foldl_first_occurrence first rest
    have hmax := foldl_max_strength first rest
    refine ⟨j, hj, ?_, ?_, ?_⟩
    · change class_name ++ "." ++ rest.foldl
        (fun best ext => if myStrength best < myStrength ext then ext else best) first =
        class_name ++ "." ++ (first :: rest)[j]!
      rw [heq]
    · intro i hi
      change myStrength ((first :: rest)[i]!) ≤ myStrength ((first :: rest)[j]!)
      rw [heq]
      apply hmax
      rw [getElem!_pos _ i hi]
      exact List.getElem_mem hi
    · intro i hi
      change myStrength ((first :: rest)[i]!) < myStrength ((first :: rest)[j]!)
      rw [heq]
      exact hstrict i hi

end Proof

end P153
