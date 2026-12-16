module

public import MainBound

@[expose] public section

open Real MeasureTheory Set Metric
noncomputable section
namespace Balanced
open Geometry

/-- The angular exponent is m+2 on the chord denominator for p=2m+2.
Choose the allowed width before any sites, scales, profiles, or frequencies.
B is an analytic periodic block. H in the previous lemma is the product
of one phase factor and a bounded multiplier including the contour slope. -/
theorem uniform_fourier (m : ℕ) :
    let p := 2*m+2
    let J := m+2
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (g : Geometry (Fin m)) (ε C c T : ℝ)
      (x : ℝ → Fin m → ℝ) (i : Fin m) (B : ℂ → ℂ) (v M : ℝ → ℂ)
      (V U : ℝ → ℝ → ℂ),
      0 < ε → ε ≤ ε₀ → 0 ≤ C → 0 < c → 1 ≤ T →
      (∀ k, g.r k ≤ 1) → (∀ k, T ≤ g.mass k) →
      (∀ t k, |x t k| ≤ π) → (∀ t k, g.d t k = g.r k + |x t k|) →
      Function.Periodic B ((2*π:ℝ):ℂ) →
      g.curve ε (2*π) = g.curve ε 0 + ((2*π:ℝ):ℂ) →
      Continuous (g.curve ε) →
      (∀ t ∈ Ioo 0 (2*π), HasDerivWithinAt (g.curve ε) (v t) (Ioi t) t) →
      (∀ t : ℝ, ∃ r : ℝ, ‖g.curve ε t - t‖ < r ∧ DifferentiableOn ℂ B (ball (t:ℂ) r)) →
      (∀ t, ‖V t 0‖ = 1) →
      (∀ t, ∀ y ∈ Icc 0 (ε*g.D t), HasDerivAt (V t) (-U t y*V t y) y) →
      (∀ t, ∀ y ∈ Icc 0 (ε*g.D t), 2*c*g.Y t ≤ (U t y).re*(ε*g.D t)) →
      (∀ t, ‖M t‖ ≤ C) →
      let H := fun t => M t * V t (ε*g.D t)
      (∀ t, B (g.curve ε t)*v t = g.block p J x ε H i t) →
      (∀ k : ℕ, Integrable (fun t => g.block p J x ε H i t * g.wave ε t^k) arc) →
      Summable (fun k : ℕ => (1+g.r i*k)*‖coef B k‖) ∧
      ∑' k : ℕ, (1+g.r i*k)*‖coef B k‖ ≤
        prefactor p (3*L^J*3^p*C) ε c T * ((m:ℝ)*2) / g.mass i ^ p := by
  intro p J
  obtain ⟨ε₀,p₀,bound⟩ := fourier_bound p J
  refine ⟨ε₀,p₀,?_⟩
  intro g ε C c T x i B v M V U pe sm hC hc ht sr floor hx hd per ep co der patch unit ode sp hm H val hi
  have eq := g.shifted (ε:=ε) B v _ per ep co der patch val hi
  have decay (t) : ‖H t‖ ≤ C*exp (-(2*c*g.Y t)) := by
    unfold H
    rw [norm_mul]
    exact mul_le_mul (hm t) (g.phase_decay pe V U unit ode sp t) (norm_nonneg _) hC
  simpa only [Fintype.card_fin] using bound (Fin m) g ε C c T x H i (coef B)
    pe sm hC hc ht sr floor hx hd decay hi eq
end Balanced
