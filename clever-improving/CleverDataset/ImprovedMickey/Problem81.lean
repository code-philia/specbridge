import CleverImports

/-
Function: def numerical_letter_grade(grades: list[float]) -> list[str]

It is the last week of the semester and the teacher has to give the grades
to students. The teacher has been making her own algorithm for grading.
The only problem is, she has lost the code she used for grading.
She has given you a list of GPAs for some students and you have to write
a function that can output a list of letter grades using the following table:
         GPA       |    Letter grade
          4.0                A+
        > 3.7                A
        > 3.3                A-
        > 3.0                B+
        > 2.7                B
        > 2.3                B-
        > 2.0                C+
        > 1.7                C
        > 1.3                C-
        > 1.0                D+
        > 0.7                D
        > 0.0                D-
          0.0                E
Each GPA is in [0.0, 4.0]. Apply the table from top to bottom and return one letter grade per GPA in input order.
Example:
numerical_letter_grade([4.0, 3, 1.7, 2, 3.5]) ==> ['A+', 'B', 'C-', 'C', 'A-']
-/

namespace P081

namespace Spec

-- Ground-truth specification

def precondition
    (grades : List Float) : Prop :=
  ∀ grade ∈ grades, 0.0 ≤ grade ∧ grade ≤ 4.0

def postcondition
    (grades : List Float)
    (h_pre : precondition grades)
    (implementation :
      (grades : List Float) →
      (h_pre : precondition grades) →
      List String)
    (result : List String) : Prop :=
  result = grades.map (fun grade =>
      if 4.0 ≤ grade then "A+"
      else if 3.7 < grade then "A"
      else if 3.3 < grade then "A-"
      else if 3.0 < grade then "B+"
      else if 2.7 < grade then "B"
      else if 2.3 < grade then "B-"
      else if 2.0 < grade then "C+"
      else if 1.7 < grade then "C"
      else if 1.3 < grade then "C-"
      else if 1.0 < grade then "D+"
      else if 0.7 < grade then "D"
      else if 0.0 < grade then "D-"
      else "E")

def problem_spec
    (implementation : List Float → List String)
    (grades : List Float) : Prop :=
  ∀ h_pre : precondition grades,
    postcondition grades h_pre
      (fun grades _ => implementation grades)
      (implementation grades)

end Spec

namespace Impl

def implementation (grades : List Float) : List String :=
  grades.map (fun grade =>
    if 4.0 ≤ grade then "A+"
    else if 3.7 < grade then "A"
    else if 3.3 < grade then "A-"
    else if 3.0 < grade then "B+"
    else if 2.7 < grade then "B"
    else if 2.3 < grade then "B-"
    else if 2.0 < grade then "C+"
    else if 1.7 < grade then "C"
    else if 1.3 < grade then "C-"
    else if 1.0 < grade then "D+"
    else if 0.7 < grade then "D"
    else if 0.0 < grade then "D-"
    else "E")

end Impl

namespace Proof

open Impl

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(grades: List Float)
: Spec.problem_spec Impl.implementation grades
:= by
  intro _
  rfl

end Proof

end P081
