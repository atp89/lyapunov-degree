module

public import Composition

@[expose] public section

open Real Collision Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w d : ℝ} {P : Profile m p M} {Y : ℂ → ℂ}
structure Match (P : Profile m p M) (w : ℝ) (Y : ℂ → ℂ) where
  analytic : AnalyticOnNhd ℂ Y (closedBall 0 (exp w))
  Z : ℂ → ℂ
  realZ : ∀ x : ℝ, Z x = P.A x
  cap : ∀ z : ℂ, |z.im| ≤ w → ‖Z z‖ ≤ M
  hol : ∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ Z z
  law : ∀ x : ℝ, 1 + (D Y x).re = P.U x

namespace Match
variable (F : Match P w Y)
include F
theorem slope (z : ℂ) (h : |z.im| ≤ w) : DifferentiableAt ℂ (D Y) z := by
  have b : mode z ∈ closedBall (0:ℂ) (exp w) := by
    rw [mem_closedBall,dist_zero_right,mode,Complex.norm_exp,Complex.mul_I_re,exp_le_exp]
    exact (neg_le_abs _).trans h
  have d : DifferentiableAt ℂ mode z := by unfold mode;fun_prop
  exact d.mul ((F.analytic.deriv _ b).differentiableAt.comp z d)
theorem cont (z : ℂ) (h : |z.im| ≤ w) : DifferentiableAt ℂ (profile Y) z := by
  have a := (F.slope (conj z) (by rwa [Complex.conj_im,abs_neg])).conj_conj
  rw [starRingEnd_self_apply] at a
  exact differentiableAt_const _ |>.add (((F.slope z h).add a).div_const _)
def model (z : ℂ) := F.Z z * ∏ j, factor (P.b j) (z-P.a j)
theorem real_match (x : ℝ) : profile Y x = F.model x := by
  have u := congrArg Complex.ofReal (F.law x)
  rw [Profile.U,Ordered.raw] at u
  push_cast at u
  unfold model profile
  simp only [F.realZ,factor_real,Complex.conj_ofReal,Complex.add_conj]
  unfold Profile.s at u
  rw [←u];push_cast;ring
theorem identity (pw : 0 < w) (z : ℂ) (h : |z.im| ≤ w/2) : profile Y z = F.model z := by
  let a := (z.re:ℂ)
  have mem : z ∈ ball a w := by
    rw [mem_ball,dist_eq_norm,show z-a=(z.im:ℂ)*Complex.I by
      unfold a;linear_combination -1*Complex.re_add_im z,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have u (v : ℂ) (hv : v ∈ ball a w) : |v.im| < w := by
    have e := (Complex.abs_im_le_norm (v-a)).trans_lt (mem_ball_iff_norm.mp hv)
    simpa [a] using e
  have g : DifferentiableOn ℂ (profile Y) (ball a w) :=
    fun v hv => (F.cont v (u v hv).le).differentiableWithinAt
  have q : DifferentiableOn ℂ F.model (ball a w) := by
    intro v hv
    have b : DifferentiableAt ℂ (fun y : ℂ => ∏ j, factor (P.b j) (y-P.a j)) v := by
      unfold factor;fun_prop
    exact ((F.hol v (u v hv)).mul b).differentiableWithinAt
  apply (g.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (q.analyticOnNhd isOpen_ball) (convex_ball a w).isPreconnected (mem_ball_self pw) _ mem
  apply Metric.mem_closure_iff.mpr
  intro ε pe
  refine ⟨((z.re+ε/2:ℝ):ℂ),⟨F.real_match _,?_⟩,?_⟩
  · intro eq
    change ((z.re+ε/2:ℝ):ℂ) = (z.re:ℂ) at eq
    have := Complex.ofReal_injective eq;linarith
  · unfold a;rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,add_sub_cancel_left,
      abs_of_pos (by positivity)];linarith
def generate (pw : 0 < w) : Generator P (w/2) Y where
  pw := by positivity
  analytic := fun z hz => F.analytic z ((closedBall_subset_closedBall
    (exp_le_exp.mpr (by linarith : w/2 ≤ w))) hz)
  Z := F.Z
  realZ := F.realZ
  cap := fun z hz => F.cap z (by linarith)
  fac := F.identity pw
end Match

theorem lower_law (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.sigma ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, Cert (angular Y d) j → scale P.sigma d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := angular_obstruction m pp pm (show 0 < w/2 by positivity)
  exact ⟨B,τ,hb,pt,fun P Y F => v P Y (F.generate pw)⟩
end DegreeLaw
