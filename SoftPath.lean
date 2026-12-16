module

public import SoftSlope

@[expose] public section

open Balanced Real Finset OneWindow MeasureTheory Metric Set Collision
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m)) (e : ℝ)
def path (s : ℝ) : ℂ := s+((e*height g s:ℝ):ℂ)*Complex.I
def tangent (s : ℝ) : ℂ := 1+((e*slope g s:ℝ):ℂ)*Complex.I
def tone (z : ℂ) := Complex.exp (z*Complex.I)
def node (s : ℝ) := tone (path g e s)
theorem pathD (s : ℝ) : HasDerivAt (path g e) (tangent g e s) s := by
  unfold path tangent;simpa only [Complex.ofReal_one] using!
    (hasDerivAt_id' s).ofReal_comp.add (((derivative g s).const_mul e).ofReal_comp.mul_const Complex.I)
theorem pathC : Continuous (path g e) := continuous_iff_continuousAt.mpr fun s => (pathD g e s).continuousAt
theorem tanC : Continuous (tangent g e) := by
  have := slCont g
  unfold tangent;fun_prop
theorem tanB (pe : 0 < e) (se : e ≤ 1) (s : ℝ) : ‖tangent g e s‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pe]
  nlinarith only [mul_le_mul_of_nonneg_left (bound g s) pe.le,se]
theorem ends : path g e (2*π) = path g e 0 + ((2*π:ℝ):ℂ) := by
  have h := periodic g 0
  rw [zero_add] at h
  unfold path; rw [h,Complex.ofReal_zero,zero_add,add_comm]
theorem jump (pe : 0 < e) (s : ℝ) : ‖path g e s-s‖ ≤ e*g.D s := by
  unfold path;rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (mul_pos pe (positive g s))]
  exact mul_le_mul_of_nonneg_left (size g s).1 pe.le
theorem nodeEq (s) : node g e s = (exp (-(e*height g s)):ℂ)*circle s := by
  unfold node tone path circle
  rw [Complex.ofReal_exp,←Complex.exp_add]
  congr 1;rw [Complex.ofReal_neg]; linear_combination ((e*height g s:ℝ):ℂ)*Complex.I_sq
theorem nodeNorm (s) : ‖node g e s‖ = exp (-(e*height g s)) := by
  rw [nodeEq,norm_mul,circle_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
def thin (m : ℕ) (e : ℝ) := e/scale m
theorem thickness (pe : 0 < e) (s : ℝ) : thin m e*g.D s ≤ e*height g s := by
  unfold thin
  rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le (sc g)),mul_assoc,mul_comm (height g s)]
  exact mul_le_mul_of_nonneg_left (size g s).2 pe.le
theorem toneP : Function.Periodic tone ((2*π:ℝ):ℂ) := by
  intro t; unfold tone
  push_cast;rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
def Local (F : ℂ → ℂ) : Prop :=
  Function.Periodic F ((2*π:ℝ):ℂ) ∧ ∀ s : ℝ, DifferentiableOn ℂ F (ball (s:ℂ) (2*e*g.D s))
def normal : ℂ := (((2*π:ℝ):ℂ))⁻¹
def coeff (F : ℂ → ℂ) (k : ℕ) := ∫ s in (0:ℝ)..2*π, normal * F s * tone s ^ (k+1)
def density (F : ℂ → ℂ) (s : ℝ) := normal * F (path g e s)*tangent g e s
theorem moments (pe : 0 < e) {F : ℂ → ℂ} (h : Local g e F) (k : ℕ) :
    Integrable (fun s => density g e F s*node g e s^(k+1)) Balanced.arc ∧
    coeff F k = ∫ s, density g e F s*node g e s^(k+1) ∂Balanced.arc := by
  let f := fun z => normal * F z*tone z^(k+1)
  have p : 0 ≤ 2*π := by positivity
  have per : Function.Periodic f ((2*π:ℝ):ℂ) := by
    intro z; simp only [f,h.1 z,toneP z]
  have patch (s : ℝ) : DifferentiableOn ℂ f (ball (s:ℂ) (2*e*g.D s)) :=
    ((h.2 s).const_mul normal).mul ((show Differentiable ℂ tone by unfold tone;fun_prop).pow _).differentiableOn
  have gt (s : ℝ) : ‖path g e s-s‖ < 2*e*g.D s :=
    (jump g e pe s).trans_lt (by nlinarith [mul_pos pe (posD g s)])
  have top : Continuous (fun t : ℝ => f t) := by
    apply continuous_iff_continuousAt.mpr;intro t
    exact ((patch t).differentiableAt (ball_mem_nhds _ ((norm_nonneg _).trans_lt (gt t)))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have bot : Continuous (fun t => f (path g e t)*tangent g e t) := by
    apply Continuous.mul _ (tanC g e)
    apply continuous_iff_continuousAt.mpr; intro t
    have mem : path g e t ∈ ball (t:ℂ) (2*e*g.D t) := by rw [mem_ball,dist_eq_norm]; exact gt t
    exact ((patch t).differentiableAt (isOpen_ball.mem_nhds mem)).continuousAt.comp (pathC g e).continuousAt
  have eq : (fun t => f (path g e t)*tangent g e t) = fun t => density g e F t*node g e t^(k+1) := by
    funext t; unfold f density node;ring
  have res := Balanced.move p f _ _ per (ends g e) (pathC g e)
    (fun s _ => (pathD g e s).hasDerivWithinAt) (fun s _ => ⟨_,gt s,patch s⟩)
    (top.intervalIntegrable _ _) (bot.intervalIntegrable _ _)
  rw [eq] at bot
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp (bot.intervalIntegrable _ _),?_⟩
  change coeff F k = ∫ s in (0:ℝ)..2*π, (fun t => f (path g e t)*tangent g e t) s at res
  rw [eq,intervalIntegral.integral_of_le p] at res
  exact res
end Soft
