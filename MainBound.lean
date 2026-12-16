module

public import Vertical
public import Deform

@[expose] public section

open Real MeasureTheory Set Metric
noncomputable section
namespace Balanced
def osc (z : ℂ) := Complex.exp (-z*Complex.I)
def coef (B : ℂ → ℂ) (k : ℕ) :=
  ∫ t in (0:ℝ)..2*π, B t * osc t ^ k

theorem osc_period : Function.Periodic osc ((2*π:ℝ):ℂ) := by
  intro t
  unfold osc
  push_cast
  rw [neg_add,add_mul,Complex.exp_add,neg_mul (2*(π:ℂ)),Complex.exp_neg,
    Complex.exp_two_pi_mul_I,inv_one,mul_one]

namespace Geometry
variable {ι : Type} [Fintype ι] (g : Geometry ι)

def curve (ε t : ℝ) : ℂ := t - ((ε*g.D t:ℝ):ℂ)*Complex.I

theorem oscillation (ε t : ℝ) : osc (g.curve ε t) = g.wave ε t := by
  unfold osc curve wave
  congr 1
  linear_combination ((ε*g.D t:ℝ):ℂ)*Complex.I_sq

theorem shifted {ε : ℝ} (B : ℂ → ℂ) (v W : ℝ → ℂ)
    (per : Function.Periodic B ((2*π:ℝ):ℂ))
    (endpt : g.curve ε (2*π) = g.curve ε 0 + ((2*π:ℝ):ℂ))
    (cont : Continuous (g.curve ε))
    (der : ∀ t ∈ Ioo 0 (2*π), HasDerivWithinAt (g.curve ε) (v t) (Ioi t) t)
    (patch : ∀ t : ℝ, ∃ r : ℝ, ‖g.curve ε t - t‖ < r ∧ DifferentiableOn ℂ B (ball (t:ℂ) r))
    (val : ∀ t, B (g.curve ε t)*v t = W t)
    (hi : ∀ k : ℕ, Integrable (fun t => W t * g.wave ε t^k) arc) (k : ℕ) :
    coef B k = ∫ t, W t * g.wave ε t^k ∂arc := by
  let f := fun z => B z * osc z ^ k
  have p : 0 ≤ 2*π := by positivity
  have peri : Function.Periodic f ((2*π:ℝ):ℂ) := by
    intro z
    simp only [f,per z,osc_period z]
  have dp (t : ℝ) : ∃ r : ℝ, ‖g.curve ε t - t‖ < r ∧ DifferentiableOn ℂ f (ball (t:ℂ) r) := by
    obtain ⟨r,h,a⟩ := patch t
    exact ⟨r,h,a.mul ((show Differentiable ℂ osc by unfold osc;fun_prop).pow k).differentiableOn⟩
  have top : Continuous (fun t : ℝ => f t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨r,h,a⟩ := dp t
    exact (a.differentiableAt (ball_mem_nhds _ ((norm_nonneg _).trans_lt h))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have eq : (fun t => f (g.curve ε t)*v t) = fun t => W t * g.wave ε t^k := by
    funext t
    unfold f
    rw [g.oscillation,←val]
    ring
  have bot : IntervalIntegrable (fun t => f (g.curve ε t)*v t) volume 0 (2*π) := by
    rw [eq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr (hi k)
  have e := move p f _ _ peri endpt cont der (fun t _ => dp t) (top.intervalIntegrable _ _) bot
  change coef B k = ∫ t in (0:ℝ)..2*π, (fun t => f (g.curve ε t)*v t) t at e
  rw [eq,intervalIntegral.integral_of_le p] at e
  exact e

theorem phase_decay {c ε : ℝ} (pe : 0 < ε) (V U : ℝ → ℝ → ℂ)
    (unit : ∀ t, ‖V t 0‖ = 1)
    (ode : ∀ t, ∀ y ∈ Icc 0 (ε*g.D t), HasDerivAt (V t) (-U t y*V t y) y)
    (speed : ∀ t, ∀ y ∈ Icc 0 (ε*g.D t), 2*c*g.Y t ≤ (U t y).re*(ε*g.D t)) (t : ℝ) :
    ‖V t (ε*g.D t)‖ ≤ exp (-(2*c*g.Y t)) := by
  have pd : 0 < g.D t := (g.circ _).pos.trans_le ((g.circ _).le t)
  have b := mul_pos pe pd
  have h := vertical (a:=2*c*g.Y t/(ε*g.D t)) b.le (V t) (U t) (unit t) (ode t)
    (fun y hy => (div_le_iff₀ b).mpr (speed t y hy))
  rwa [div_mul_cancel₀ _ b.ne'] at h
end Geometry
end Balanced
