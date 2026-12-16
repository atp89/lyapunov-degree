module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Minimum polynomial Lyapunov degree for a rotating cubic

For an anisotropy parameter b in [1,B], the critical damping in this
comparison is b*w. The parameter d is the excess damping divided by b.
The constants are uniform even as b tends to one. The conclusion
includes both existence at the stated degree and minimality among
all real polynomials satisfying the strict inequalities.
-/
namespace Cubic
open Finset
noncomputable section

/-- Cartesian field with radial damping A and anisotropy b. -/
@[expose] public def fx (A b x y : ℝ) :=
  (b*(x^2-y^2)-A*(x^2+y^2))*x - (x^2+y^2)*y
/-- Second component of the same cubic vector field. -/
@[expose] public def fy (A b x y : ℝ) :=
  (b*(x^2-y^2)-A*(x^2+y^2))*y + (x^2+y^2)*x

/-- A sequence of functions of the two Cartesian coordinates. -/
public abbrev Slices := ℕ → ℝ → ℝ → ℝ
/-- Sum of the homogeneous components from degree zero through k. -/
@[expose] public def value (k : ℕ) (u : Slices) (x y : ℝ) :=
  ∑ j ∈ range (k+1), u j x y

/-- The nonnegative branch of the two algebraic parameters. -/
@[expose] public def Params (b m w : ℝ) :=
  m ∈ Set.Icc (0:ℝ) 1 ∧ b^2*(1-m)^3 = 1 ∧ 0 ≤ w ∧ w^2=m^3

/-- Finite sums of ordinary degree-k monomials with real coefficients. -/
public inductive Binary : ℕ → (ℝ → ℝ → ℝ) → Prop where
  | zero (k : ℕ) : Binary k (fun _ _ => 0)
  | term (c : ℝ) (i j : ℕ) : Binary (i+j) (fun x y => c*x^i*y^j)
  | add {k : ℕ} {u w : ℝ → ℝ → ℝ} :
      Binary k u → Binary k w → Binary k (fun x y => u x y+w x y)

/-- An exact degree, with no derivative data required from the polynomial.
The last inequality is the ordinary directional derivative at (x,y). -/
@[expose] public def Certificate (k : ℕ) (A b : ℝ) : Prop :=
  0 < k ∧ ∃ u : Slices,
  (∀ j ≤ k, Binary j (u j)) ∧ value k u 0 0 = 0 ∧
  (∃ x y, u k x y ≠ 0) ∧
  ∀ x y, 0 < x^2+y^2 → 0 < value k u x y ∧
    deriv (fun t => value k u (x+t*fx A b x y) (y+t*fy A b x y)) 0 < 0

/-- Uniform two-sided law for the least total degree of a strict polynomial
Lyapunov function for this rotating cubic. -/
public theorem minimum_polynomial_degree (B : ℝ) (hB : 1 ≤ B) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ b : ℝ, 1 ≤ b → b ≤ B →
      ∃ m w : ℝ, Params b m w ∧
      ∀ A : ℝ, let d := (A-b*w)/b
               0 < d → d ≤ 1 →
                ∃ D : ℕ, Certificate D A b ∧ (∀ j, Certificate j A b → D ≤ j) ∧
                  lo*(d^2+m^3) ≤ d^10*(D:ℝ)^8 ∧
                  d^10*(D:ℝ)^8 ≤ hi*(d^2+m^3) := by
  sorry

end
end Cubic
