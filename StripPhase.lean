module

public import ComplexProduct

@[expose] public section

open Real Collision Ordered Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w e L : ℝ} {P : Profile m p M}
structure StripPhase (P : Profile m p M) (w : ℝ) where
  pw : 0 < w
  h : ℂ → ℂ
  Z : ℂ → ℂ
  realZ : ∀ x : ℝ, Z x = P.A x
  cap : ∀ z : ℂ, |z.im| ≤ w → ‖Z z‖ ≤ M
  refl : ∀ z : ℂ, |z.im| ≤ w → (h (conj z)).re = -(h z).re
  der : ∀ z : ℂ, |z.im| ≤ w → HasDerivAt h
    (Complex.I * (Z z * ∏ j, factor (P.b j) (z-P.a j))) z
namespace StripPhase
variable (F : StripPhase P w)
theorem real_der (x : ℝ) : HasDerivAt F.h (Complex.I*(P.U x:ℂ)) (x:ℂ) := by
  have t := F.der x (by simpa using F.pw.le)
  rw [F.realZ] at t
  simpa only [factor_real,Profile.U,raw,Profile.s,Complex.ofReal_mul,Complex.ofReal_prod] using t
theorem zero (x : ℝ) : (F.h x).re = 0 := by
  have t := F.refl x (by simpa using F.pw.le)
  rw [Complex.conj_ofReal] at t;linarith
def bound (m : ℕ) (M L : ℝ) := M * ((1+64*L)^2)^m
theorem near {z : ℂ} {x r : ℝ} (h : ‖z-(x:ℂ)‖ ≤ r) (s : r ≤ w) :
    |z.im| ≤ w := by
  simpa using (Complex.abs_im_le_norm (z-(x:ℂ))).trans (h.trans s)
theorem deriv_bound (c : Constants m p M e L) (i : Fin m) {R : ℝ} (pr : 0 < R)
    (tiny : 32*L*R ≤ min w 1) (z : ℂ) (hz : ‖z-(P.a i:ℂ)‖ ≤ 32*L*R) :
    ‖deriv F.h z‖ ≤ bound m M L * volume (P.factors i R) := by
  have a := near hz (tiny.trans (min_le_left _ _))
  have pm := c.pm
  have eq := (F.der z a).deriv
  rw [eq,norm_mul,Complex.norm_I,one_mul,norm_mul,norm_prod,bound,mul_assoc]
  apply mul_le_mul (F.cap z a) _ (prod_nonneg fun _ _ => norm_nonneg _) pm.le
  have u (j : Fin m) : ‖factor (P.b j) (z-P.a j)‖ ≤ (1+64*L)^2*(P.factors i R j)^2 := by
    have q := factor_bound (P.bn j) (P.bo j) (P.a i) (P.a j)
      (hz.trans (tiny.trans (min_le_right _ _)))
    rw [add_sub_cancel] at q
    apply q.trans
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by have := P.bn j;have := arc_nn (P.a i) (P.a j);positivity)
    unfold Profile.factors Profile.off
    have pl := c.pl
    linarith only [hz,pr,mul_nonneg (show 0 ≤ L by linarith) (P.off_nn i j) |>
      (fun h => show 0 ≤ L*(arc (P.a i) (P.a j)+P.b j) from h)]
  have l := prod_le_prod₀ (s:=univ) (fun j _ => norm_nonneg _) (fun j _ => u j)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,volume] using l

theorem growth_cap (c : Constants m p M e L) (i : Fin m) {R : ℝ} (pr : 0 < R)
    (tiny : 32*L*R ≤ min w 1) (z : ℂ) (hz : ‖z-(P.a i:ℂ)‖ ≤ 32*L*R) :
    (F.h z).re ≤ (32*L*bound m M L)*mass R (P.off i) := by
  have lp : 0 < L := by linarith [c.pl]
  have pm := c.pm
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=F.h)
    (fun z hz => (F.der z (near (mem_closedBall_iff_norm.mp hz) (tiny.trans (min_le_left _ _)))).differentiableAt)
    (fun z h => F.deriv_bound c i pr tiny z (mem_closedBall_iff_norm.mp h))
    (convex_closedBall (P.a i:ℂ) (32*L*R)) (mem_closedBall_self (by positivity))
    (mem_closedBall_iff_norm.mpr hz)
  have nn : 0 ≤ volume (P.factors i R) := prod_nonneg fun _ _ => sq_nonneg _
  have low := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re,F.zero,sub_zero] at low
  have v := low.trans (mul_le_mul_of_nonneg_left hz
    (show 0 ≤ bound m M L * volume (P.factors i R) by unfold bound;positivity))
  change _ ≤ (32*L*bound m M L)*(R*volume (P.factors i R))
  linarith only [v]
end StripPhase
end DegreeLaw
