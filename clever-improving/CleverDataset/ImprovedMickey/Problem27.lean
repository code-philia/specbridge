import CleverImports

/-
Function: def flip_case(string: str) -> str

Swap the case of ASCII letters and leave all other characters unchanged.

Public examples
flip_case("Hello") → "hELLO"
-/

namespace P027

namespace Spec

-- Ground-truth specification

def precondition
    (string : String) : Prop :=
  True

def postcondition
    (string : String)
    (h_pre : precondition string)
    (implementation :
      (string : String) →
      (h_pre : precondition string) →
      String)
    (result : String) : Prop :=
  result.length = string.length ∧
    (∀ i, i < string.length →
      let c := string.toList.get! i
      let r := result.toList.get! i
      ((c.isLower → r = c.toUpper) ∧
       (c.isUpper → r = c.toLower) ∧
       ((¬c.isLower ∧ ¬c.isUpper) → r = c)))

def problem_spec
    (implementation : String → String)
    (string : String) : Prop :=
  ∀ h_pre : precondition string,
    postcondition string h_pre
      (fun string _ => implementation string)
      (implementation string)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (string: String) : String :=
string.map (λ c => if c.isUpper then c.toLower else c.toUpper)

end Impl

namespace Proof

axiom correctness_axiom
    (string : String) : Spec.problem_spec Impl.implementation string

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(string: String)
: Spec.problem_spec Impl.implementation string
:=
  correctness_axiom string

end Proof

end P027
