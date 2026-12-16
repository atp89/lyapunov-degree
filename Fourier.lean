module

public import Kernel

@[expose] public section

open Real MeasureTheory Finset
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]
namespace Geometry
variable (g : Geometry ι)
def ratio (p J : ℕ) (x : ℝ → ι → ℝ) (ε t : ℝ) (i : ι) :=
  let w := fun k => shiftWeight p J (g.A t k) (g.r k) (x t k) (-(ε*g.D t))
  w i / ∑ k, w k

def block (p J : ℕ) (x : ℝ → ι → ℝ) (ε : ℝ) (H : ℝ → ℂ) (i : ι) (t : ℝ) :=
  g.ratio p J x ε t i *
    (den (g.r i) (-(x t i)) (-(ε*g.D t)) / (g.r i:ℂ))^p * H t

def wave (ε t : ℝ) := Complex.exp (-(t:ℂ)*Complex.I - ((ε*g.D t:ℝ):ℂ))

theorem amplitude {p J : ℕ} {x : ℝ → ι → ℝ} {ε C c : ℝ} {H : ℝ → ℂ}
    (i : ι) (t : ℝ)
    (bound : ‖g.ratio p J x ε t i‖ ≤ 3*L^J * splitWeight p (g.A t) (g.d t) i)
    (kernel : ‖den (g.r i) (-(x t i)) (-(ε*g.D t))‖ ≤ 3*g.d t i)
    (phase : ‖H t‖ ≤ C*exp (-(2*c*g.Y t))) :
    g.mass i ^ p * ‖g.block p J x ε H i t‖ ≤
      (3*L^J*3^p*C)*splitWeight p (g.A t) (g.d t) i*g.A t i^p*exp (-(2*c*g.Y t)) := by
  have pm := g.mass_pos i
  have pr := (g.circ i).pos
  have q : g.mass i * (‖den (g.r i) (-(x t i)) (-(ε*g.D t))‖ / g.r i) ≤ 3*g.A t i := by
    rw [←mul_div_assoc,div_le_iff₀ pr]
    have w := mul_le_mul_of_nonneg_left kernel pm.le
    unfold A mass at *
    linarith only [w]
  have h := pow_le_pow_left₀ (by positivity) q p
  have v := mul_le_mul (mul_le_mul bound h (by positivity)
    ((norm_nonneg _).trans bound)) phase (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans bound) ((by positivity : 0 ≤ (_:ℝ)).trans h))
  unfold block
  rw [norm_mul,norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr]
  rw [mul_pow,mul_pow] at v
  linarith only [v]

/-- A common relative width works at all scales. The remaining analytic
inputs are a deformed contour identity, integrability and phase decay.
The target coefficients may include the zeroth mode. -/
theorem fourier_bound (p J : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ι : Type) [Fintype ι] (g : Geometry ι) (ε C c T : ℝ) (x : ℝ → ι → ℝ) (H : ℝ → ℂ)
      (i : ι) (coeff : ℕ → ℂ), 0 < ε → ε ≤ ε₀ → 0 ≤ C → 0 < c → 1 ≤ T →
      (∀ k, g.r k ≤ 1) → (∀ k, T ≤ g.mass k) →
      (∀ t k, |x t k| ≤ π) → (∀ t k, g.d t k = g.r k + |x t k|) →
      (∀ t, ‖H t‖ ≤ C*exp (-(2*c*g.Y t))) →
      (∀ k : ℕ, Integrable (fun t => g.block p J x ε H i t * g.wave ε t^k) arc) →
      (∀ k, coeff k = ∫ t, g.block p J x ε H i t * g.wave ε t^k ∂arc) →
      Summable (fun k : ℕ => (1+g.r i*k)*‖coeff k‖) ∧
      ∑' k : ℕ, (1+g.r i*k)*‖coeff k‖ ≤
        prefactor p (3*L^J*3^p*C) ε c T * (Fintype.card ι * 2) / g.mass i ^ p := by
  obtain ⟨δ,pδ,sδ,w⟩ := stable_weights p J
  refine ⟨min δ (1/(4*(1+π))),by positivity,?_⟩
  intro ι inst g ε C c T x H i coeff pe small hC hc ht sr floor hx hd phase hi eq
  have se := small.trans (min_le_left _ _)
  have st := (le_div_iff₀ (by positivity : 0 < 4*(1+π))).mp (small.trans (min_le_right _ _))
  have pos (t) : 0 < g.D t := (g.circ _).pos.trans_le ((g.circ _).le t)
  have sh (t) : ε*g.D t ≤ 1 := by
    have l : g.D t ≤ 1+π := by unfold D;rw [hd];exact add_le_add (sr _) (hx _ _)
    linarith [mul_le_mul_of_nonneg_left l pe.le]
  refine g.projection p i (by unfold L; positivity) pe (se.trans sδ) hc ht floor sh _ _ coeff hi eq ?_ ?_
  · intro t
    simp [wave,Complex.norm_exp]
  intro t
  have up : |-(ε*g.D t)| = ε*g.D t := by rw [abs_neg,abs_of_pos (mul_pos pe (pos t))]
  have rad (k) : |-(ε*g.D t)| ≤ δ*(g.r k+|x t k|) := by
    rw [up,←hd]
    exact mul_le_mul se (g.near t k) (pos t).le pδ.le
  have sx : |-(ε*g.D t)| ≤ 1 := up.trans_le (sh t)
  have r := (w ι (g.A t) g.r (x t) _ (g.ap t) (fun k => (g.circ k).pos) (hx t) sx rad i).2.2
  have dx : (fun k => g.r k+|x t k|) = g.d t := funext (fun k => (hd t k).symm)
  rw [dx] at r
  apply g.amplitude i t r _ (phase t)
  have a : 4*(1+π ) * |-(ε*g.D t)| ≤ g.r i+|-(x t i)| := by
    rw [up,abs_neg,←hd]
    linarith only [mul_le_mul_of_nonneg_right st (pos t).le, g.near t i,
      show g.D t = g.d t (g.j t) from rfl]
  have e := (den_bounds (g.circ i).pos (sr i) (by rw [abs_neg]; exact hx t i) sx a).2
  rwa [abs_neg,←hd] at e
end Geometry
end Balanced
