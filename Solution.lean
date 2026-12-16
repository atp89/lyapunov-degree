module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.CauchyIntegral
public import AuditSpec

/-!
# Minimum polynomial Lyapunov degree for colliding angular profiles

The first theorem bounds the least degree uniformly over a fixed analytic
class of rotating fields. Sites may coincide and lifts may vary independently.
The second gives a concrete quintic family. The constants precede the choice
of positions, lifts and damping. All strict real polynomial certificates
are eligible, including sums of terms of different degrees.
-/

open Real Finset
noncomputable section
namespace CollisionDegree

/-- Shortest arc length. Translate the difference into [-π,π). -/
@[expose] public def arc (x y : ℝ) : ℝ :=
  let n : ℤ := Classical.choose
    (existsUnique_add_zsmul_mem_Ico (mul_pos (zero_lt_two : (0:ℝ) < 2) pi_pos) (x-y) (-π)).exists
  |x-y+(n:ℝ)*(2*π)|

/-- Degree j homogeneous component with coefficient c i on the term with x exponent i. -/
@[expose] public def layer (c : ℕ → ℝ) (j : ℕ) (x y : ℝ) :=
  ∑ i ∈ range (j+1), c i*x^i*y^(j-i)
/-- Sum of all homogeneous components through total degree d. -/
@[expose] public def evalAt (c : ℕ → ℕ → ℝ) (d : ℕ) (x y : ℝ) :=
  ∑ j ∈ range (d+1), layer (c j) j x y

/-- A nonzero top layer, global positivity and a strictly negative directional derivative. -/
@[expose] public def strict (F H : ℝ → ℝ → ℝ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ c : ℕ → ℕ → ℝ, evalAt c d 0 0 = 0 ∧
  (∃ x y, layer (c d) d x y ≠ 0) ∧
  ∀ x y, (x ≠ 0 ∨ y ≠ 0) → 0 < evalAt c d x y ∧
    ∃ a : ℝ, a < 0 ∧ HasDerivAt (fun t => evalAt c d (x+t*F x y) (y+t*H x y)) a 0

/-- Positive rotation and prescribed radial change per unit angle off zero. -/
@[expose] public def kin (F H : ℝ → ℝ → ℝ) (G : ℝ → ℝ) :=
  ∀ t r : ℝ, 0 < r →
    let x := r*cos t
    let y := r*sin t
    0 < x*H x y-y*F x y ∧ x*F x y+y*H x y=G t*(x*H x y-y*F x y)

/-- Boundary value of the logarithmic-coordinate derivative of the generator. -/
@[expose] public def entry (Y : ℂ → ℂ) (t : ℝ) :=
  let z := Complex.exp ((t:ℂ)*Complex.I)
  z*deriv Y z

/-- Local collision scale, including the factor for the site itself. -/
@[expose] public def massAt {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :=
  b i * ∏ j, (b i + arc (a i) (a j) + b j)^2

/-- The uniform two-sided degree law, with the continuous limit at zero mass. -/
public theorem minimum_degree (m : ℕ) (hm : 0 < m) (p M w : ℝ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
    ∀ (a b : Fin m → ℝ) (A : ℝ → ℝ) (Y Z : ℂ → ℂ),
    (∀ i, 0 ≤ b i ∧ b i ≤ 1) → (∀ t, p ≤ A t ∧ A t ≤ M) →
    (∀ x y, (1+π)*|A y-A x| ≤ M*arc x y) →
    AnalyticOnNhd ℂ Y (Metric.closedBall 0 (exp w)) →
    (∀ t : ℝ, Z t = (A t : ℂ)) →
    (∀ z : ℂ, |z.im| ≤ w → ‖Z z‖ ≤ M) →
    (∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ Z z) →
    (∀ t, 1 + (entry Y t).re =
      A t * ∏ i, (b i^2+2*(1-b i)*(1-cos (t-a i)))) →
    ∀ ρ, IsLeast (Set.range (massAt a b)) ρ → ρ ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, kin F H (fun t => -(entry Y (2*t)).im-d) →
    ∃ k : ℕ, IsLeast {j | strict F H j} k ∧
      let S := if ρ = 0 then 1/d else log (1+ρ/d)/ρ
      S ≤ B*k ∧ (k:ℝ) ≤ (4*B+4)*S := by
  exact AuditSpec.audit m hm p M w pp pm pw

/-- Explicit two-site family with angles a and -a and common lift b. -/
@[expose] public def radial (a b d x y : ℝ) :=
  let N := 1+(1-b)^4+4*(1-b)^2*cos a^2
  let L := -4*(1+(1-b)^2)*(1-b)*cos a/N
  let C := (1-b)^2/N
  (-L)*(2*x*y)*(x^2+y^2)-2*C*(4*x*y*(x^2-y^2))-d*(x^2+y^2)^2

/-- First Cartesian component of the two-site quintic vector field. -/
@[expose] public def fx (a b d x y : ℝ) := radial a b d x y*x-(x^2+y^2)^2*y
/-- Second Cartesian component of the two-site quintic vector field. -/
@[expose] public def fy (a b d x y : ℝ) := radial a b d x y*y+(x^2+y^2)^2*x

/-- Collision mass of the equal-lift pair at a and its negative. -/
@[expose] public def pairMass (a b : ℝ) := 4*b^3*(2*b+arc a (-a))^2

/-- The mass equals 16 b^5 at a = 0 and vanishes at zero lift. -/
public theorem quintic_degree :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
    ∀ a b : ℝ, 0 ≤ b → b ≤ 1 → pairMass a b ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 →
    ∃ k : ℕ, IsLeast {j | strict (fx a b d) (fy a b d) j} k ∧
      let ρ := pairMass a b
      let S := if ρ = 0 then 1/d else log (1+ρ/d)/ρ
      S ≤ B*k ∧ (k:ℝ) ≤ (4*B+4)*S := by
  obtain ⟨τ,B,pt,pb,law⟩ := Soft.Example.pairLaw
  refine ⟨τ,B,pt,pb,?_⟩
  intro a b hb ub small d pd dd
  obtain ⟨k,hk,low,u,v⟩ := law a b hb ub small d pd dd
  refine ⟨k,⟨(AuditSpec.equivalence _ _ k).mp hk,fun j hj => low j ((AuditSpec.equivalence _ _ j).mpr hj)⟩,?_⟩
  have pe : DegreeLaw.Pair.size a b = pairMass a b := rfl
  simpa only [Collision.scale,one_div,pe] using And.intro u v

end CollisionDegree
