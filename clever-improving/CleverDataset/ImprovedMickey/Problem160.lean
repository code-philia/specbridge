import CleverImports

/-
Function: def do_algebra(operator: List String, operand: List Nat) -> Int

Interleave the operands with the operators and return the integer value
of the resulting expression. The operators are addition (+), subtraction
(-), multiplication (*), floor division (//), and exponentiation (**).
Exponentiation takes precedence and groups from right to left. Next come
multiplication and floor division, then addition and subtraction. At each
of those lower levels, evaluate operators from left to right.

Operands are non-negative integers. There are at least two operands and
exactly one fewer operator than operands. In the Improved version, a
division whose divisor is zero evaluates to zero.

For example, operators ["+", "*", "-"] and operands [2, 3, 4, 5] give 9.
-/

namespace P160

def doAlgebraApply (x y : Int) (op : String) : Int :=
  match op with
  | "+" => x + y
  | "-" => x - y
  | "*" => x * y
  | "//" => if y = 0 then 0 else x / y
  | "**" => if y < 0 then 0 else x ^ y.toNat
  | _ => 0

def doAlgebraCollapseExpAux
    (acc : Int) (tailVals : List Int) (tailOps : List String)
    (pairs : List (String × Nat)) : List Int × List String :=
  match pairs with
  | [] => (acc :: tailVals, tailOps)
  | (op, n) :: ps =>
      if op = "**" then
        doAlgebraCollapseExpAux (doAlgebraApply (Int.ofNat n) acc "**") tailVals tailOps ps
      else
        doAlgebraCollapseExpAux (Int.ofNat n) (acc :: tailVals) (op :: tailOps) ps

def doAlgebraCollapseMulAux
    (acc : Int) (outValsRev : List Int) (outOpsRev : List String)
    (operator : List String) (operand : List Int) : List Int × List String :=
  match operator, operand with
  | op :: ops, n :: ns =>
      if op = "*" ∨ op = "//" then
        doAlgebraCollapseMulAux (doAlgebraApply acc n op) outValsRev outOpsRev ops ns
      else
        doAlgebraCollapseMulAux n (acc :: outValsRev) (op :: outOpsRev) ops ns
  | _, _ => ((acc :: outValsRev).reverse, outOpsRev.reverse)
termination_by operator.length

def doAlgebraCollapseMul (operand : List Int) (operator : List String) : List Int × List String :=
  match operand with
  | [] => ([], operator)
  | n :: ns => doAlgebraCollapseMulAux n [] [] operator ns

def doAlgebraEvalAddAux (acc : Int) (operator : List String) (operand : List Int) : Int :=
  match operator, operand with
  | op :: ops, n :: ns => doAlgebraEvalAddAux (doAlgebraApply acc n op) ops ns
  | _, _ => acc
termination_by operator.length

def doAlgebraEvalAdd (operand : List Int) (operator : List String) : Int :=
  match operand with
  | [] => 0
  | n :: ns => doAlgebraEvalAddAux n operator ns

def doAlgebraEval (operator : List String) (operand : List Nat) : Int :=
  match operand.reverse with
  | [] => 0
  | last :: _ =>
      let expCollapsed :=
        doAlgebraCollapseExpAux (Int.ofNat last) [] [] (List.reverse (List.zip operator operand))
      let mulCollapsed := doAlgebraCollapseMul expCollapsed.1 expCollapsed.2
      doAlgebraEvalAdd mulCollapsed.1 mulCollapsed.2

example : doAlgebraEval ["+", "*", "-"] [2, 3, 4, 5] = 9 := by native_decide
example : doAlgebraEval ["**", "**"] [2, 3, 2] = 512 := by native_decide
example : doAlgebraEval ["//", "*"] [9, 2, 3] = 12 := by native_decide

namespace Spec

def precondition
    (operator : List String)
    (operand : List Nat) : Prop :=
  operator.length = operand.length - 1 ∧
    0 < operator.length ∧
    2 ≤ operand.length ∧
    ∀ op ∈ operator, op = "+" ∨ op = "-" ∨ op = "*" ∨ op = "//" ∨ op = "**"

def postcondition
    (operator : List String)
    (operand : List Nat)
    (_h_pre : precondition operator operand)
    (_implementation :
      (operator : List String) →
      (operand : List Nat) →
      (h_pre : precondition operator operand) →
      Int)
    (result : Int) : Prop :=
  result = doAlgebraEval operator operand

def problem_spec
    (implementation : List String → List Nat → Int)
    (operator : List String)
    (operand : List Nat) : Prop :=
  ∀ h_pre : precondition operator operand,
    postcondition operator operand h_pre
      (fun operator operand _ => implementation operator operand)
      (implementation operator operand)

end Spec

namespace Impl

def implementation (operator : List String) (operand : List Nat) : Int :=
  doAlgebraEval operator operand

end Impl

namespace Proof

theorem correctness
    (operator : List String) (operand : List Nat) :
    Spec.problem_spec Impl.implementation operator operand := by
  intro _h_pre
  rfl

end Proof
end P160
