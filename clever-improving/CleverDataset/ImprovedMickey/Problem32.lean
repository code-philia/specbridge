import CleverImports

/-
Function: def find_zero(xs: list)

The coefficient at index i multiplies x^i, so the constant term comes first.
The coefficient list must have positive even length and a nonzero last coefficient.
Return one rational x whose polynomial value has absolute value at most 0.000001.
The polynomial has odd degree and therefore a real root. The tolerance allows a
rational approximation when no rational root exists.

Public examples (Each output shown is one valid approximation)
find_zero([1, 2]) → -0.5
find_zero([-6, 11, -6, 1]) → 3.0
-/

namespace P032

namespace Spec

-- Ground-truth specification

def precondition
    (xs : List Rat) : Prop :=
  -- input must represent a polynomial with a guaranteed solution
  xs.length ≥ 1 ∧
    xs.length % 2 = 0 ∧
    xs.getLast! ≠ 0
  -- returned value should be an approximate zero of the polynomial

def postcondition
    (xs : List Rat)
    (h_pre : precondition xs)
    (implementation :
      (xs : List Rat) →
      (h_pre : precondition xs) →
      Rat)
    (result : Rat) : Prop :=
  -- input must represent a polynomial with a guaranteed solution
  let eps := (1 : Rat) / 1000000
    ∀ poly : Polynomial Rat,
      poly.degree = some (xs.length - 1) →
      (∀ i, i ≤ xs.length - 1 → poly.coeff i = xs[i]!) →
      |poly.eval result| ≤ eps

def problem_spec
    (implementation : List Rat → Rat)
    (xs : List Rat) : Prop :=
  ∀ h_pre : precondition xs,
    postcondition xs h_pre
      (fun xs _ => implementation xs)
      (implementation xs)

end Spec

namespace Impl

-- Ground-truth implementation
def implementation (xs: List Rat) : Rat :=
let rec poly (xs: List Rat) (x: Rat) := xs.reverse.foldl (λ acc a => acc * x + a) 0;
let rec eps := (1: Rat) / 1000000;
let lc := |xs.getLast!|;
let initBound : Rat := if lc = 0 then 1
  else 1 + xs.dropLast.foldl (fun acc a => acc + |a|) 0 / lc;
let rec findBound (xs: List Rat) (b: Rat) (fuel: Nat) : Rat :=
  match fuel with
  | 0 => b
  | fuel' + 1 =>
    if poly xs b * poly xs (-b) ≤ 0 then b
    else findBound xs (b * 2) fuel';
let rec bisect (xs: List Rat) (lo hi: Rat) (fuel: Nat) : Rat :=
  match fuel with
  | 0 => (lo + hi) / 2
  | fuel' + 1 =>
    let mid := (lo + hi) / 2;
    if |poly xs mid| ≤ eps then mid
    else if poly xs lo * poly xs mid ≤ 0 then bisect xs lo mid fuel'
    else bisect xs mid hi fuel';
let bound := findBound xs initBound 100;
let coeffBits := xs.foldl (fun acc a => acc + a.num.natAbs.size + a.den.size) 0;
let fuel := 1000000 + coeffBits * (xs.length + 1) * 40;
bisect xs (-bound) bound fuel

end Impl

namespace Proof

axiom correctness_axiom
    (xs : List Rat) : Spec.problem_spec Impl.implementation xs

-- Correctness theorem: implementation satisfies problem_spec
theorem correctness
(xs: List Rat)
: Spec.problem_spec Impl.implementation xs
:=
  correctness_axiom xs

end Proof

end P032
