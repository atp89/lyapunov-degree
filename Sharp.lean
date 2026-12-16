module

public import WindowEnvelope

@[expose] public section

open Balanced Real Finset
noncomputable section
namespace OneWindow
variable {ι : Type} [Fintype ι] (g : Geometry ι)

theorem sharp {K : ℝ} (pk : 0 < K) (floor : ∀ i, K ≤ g.mass i)
    (diag : ∀ i, g.a i i = 0) (t : ℝ) :
    1 ≤ (weight g K t)^3 * (g.Y t/K)^4 := by
  let r := g.r (g.j t)
  have pr : 0 < r := (g.circ _).pos
  have y := posY g t
  have d := posD g t
  have x : r/g.D t ≤ weight g K t*(g.Y t/K) := by
    unfold weight
    field_simp
    linarith only [density_le g t]
  have z : (g.D t/r)^3 ≤ g.Y t/K := by
    rw [le_div_iff₀ pk,mul_comm]
    exact cubic g diag t floor
  calc
    (1:ℝ) = (r/g.D t)^3*(g.D t/r)^3 := by field_simp
    _ ≤ (weight g K t*(g.Y t/K))^3*(g.Y t/K) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) x 3) z (by positivity)
        (pow_nonneg ((by positivity : 0 ≤ r/g.D t).trans x) _)
    _ = _ := by ring

/-- Single-site obstruction in the unscaled distance model. Taking
d/r=u makes the inverse weight exactly u^4, with unscaled mass u^3. -/
theorem one_site (n r d : ℝ) (pn : 0 < n) (pr : 0 < r) (pd : 0 < d) :
    (n*d*d^2)/(n*r^3)=(d/r)^3 ∧
    ((n*r^3)/n*(r/d^2)/d^2) * (d/r)^4 = 1 := by
  constructor <;> field_simp
theorem integer_obstruction {a b : ℕ} (h : 3*b < 4*a) (C : ℝ) :
    ∃ u : ℝ, 1 ≤ u ∧ C*(u^3)^b < (u^4)^a := by
  let u := |C|+2
  have hu : 1 ≤ u := by unfold u;linarith [abs_nonneg C]
  have pc : C < u := by unfold u;linarith [le_abs_self C]
  have pu : 0 < u := by linarith
  refine ⟨u,hu,?_⟩
  rw [←pow_mul,←pow_mul]
  calc
    _ < u*u^(3*b) := mul_lt_mul_of_pos_right pc (by positivity)
    _ = u^(3*b+1) := by ring
    _ ≤ u^(4*a) := pow_le_pow_right₀ hu h
end OneWindow
