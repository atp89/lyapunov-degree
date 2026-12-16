module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.GCD.Basic

/-!
# An exact divisibility criterion for rational logarithmic derivatives

The two-factor equation is the algebraic obstruction in a weighted planar
Lyapunov problem. This file concerns formal polynomial derivatives only.
The dynamical reduction and the degree bounds in NOTE.md are informal.
-/

open Polynomial
namespace LyapunovDegree
variable {K : Type*} [Field K]

/-- Clearing a simple linear factor in a logarithmic derivative recovers the
difference of root multiplicities. This identity remains valid when B vanishes
at a, although only a nonzero B(a) determines the multiplicity difference. -/
public theorem residue (a : K) (B D P Q : K[X]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : (X-C a)*B*(derivative P*Q-P*derivative Q) = D*P*Q) :
    ((P.rootMultiplicity a : K) - (Q.rootMultiplicity a : K))*B.eval a = D.eval a := by sorry

/-- Each factor has a simple root away from the zero set of the other.
For coprime natural weights i and j, the displayed equation admits a nonzero
rational solution P/Q exactly when T divides n. There is no assumption that
the chosen representation P/Q is reduced. -/
public theorem two_factor [CharZero K] (A B : K[X]) (a b : K) (T n i j : ℕ)
    (cop : Nat.Coprime i j)
    (ha : A.eval a = 0) (hda : (derivative A).eval a ≠ 0) (hba : B.eval a ≠ 0)
    (hb : B.eval b = 0) (hdb : (derivative B).eval b ≠ 0) (hab : A.eval b ≠ 0) :
    (∃ P Q : K[X], P ≠ 0 ∧ Q ≠ 0 ∧
       C (T : K)*A*B*(derivative P*Q-P*derivative Q) =
       (C (n : K)*(C (i : K)*derivative A*B + C (j : K)*A*derivative B))*P*Q) ↔
       T ∣ n := by sorry

end LyapunovDegree
