module

public import WindowSlope
public import OrderedFlow

@[expose] public section

open Real OneWindow Metric Set Finset Ordered
open Balanced (Geometry)
noncomputable section
namespace Soft
variable {m : ℕ} {a e q l M : ℝ} {g : Geometry (Fin m)} {U V : ℂ → ℂ}
def speedC (m : ℕ) (M l : ℝ) := M+l*(m*(Ordered.C*4^m))
theorem baseBound (f : Frame m) : f.B ≤ f.S := by
  apply prod_le_prod₀
  · intro i _;unfold base; nlinarith [f.bo i,cos_le_one (f.s i)]
  intro i _
  exact (base_bounds (f.bn i) (f.bo i) (f.sn i) (f.sp i)).2.trans
    (pow_le_pow_left₀ (add_nonneg (f.bn i) (f.sn i)) (add_le_add_left (f.br i) _) _)
theorem frameCeiling (f : Frame m) (x : Fin m → ℝ) (sx : ∀ i, f.s i=|x i|)
    {gap b : ℝ} (cut : f.Cut q gap) (Z : ℂ) (hz : ‖Z‖ ≤ M) (pb : 0 ≤ b) (bl : b ≤ l) :
    ‖f.complexU x Z q b 0‖ ≤ speedC m M l*f.S := by
  have B : (∏ i,zB (f.b i) (x i) 0) = (f.B:ℂ) := by
    unfold Frame.B;rw [Complex.ofReal_prod];apply prod_congr rfl
    intro i _;simp [zB,base,sx]
  have K : (∑ i, (q:ℂ)^i.val*zK (f.r i) (f.y i) 0) = (f.corr q:ℂ) := by
    unfold Frame.corr;rw [Complex.ofReal_sum];apply sum_congr rfl
    intro i _;simp [Frame.term,Ordered.K,zK,Balanced.displaced,Balanced.chord]
  rw [Frame.complexU,B,K]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg f.bnn,abs_of_nonneg pb,abs_of_pos f.pt]
  unfold speedC
  linarith only [mul_le_mul hz (baseBound f) f.bnn ((norm_nonneg Z).trans hz),
    mul_le_mul bl (f.perturb cut) (mul_nonneg f.pt.le (abs_nonneg _)) (pb.trans bl)]
theorem upperSpeed (d : Data g e a q l U) (cap : d.M ≤ M)
    (P : Phase g e (baseRate m a q l) V U) (t : ℝ) :
    ‖deriv (restrict V) t‖ ≤ 2*speedC m M l*g.Y (2*t)/g.D (2*t) := by
  let s := 2*t
  have pd := posD g s
  have pe := d.pe
  have v := P.ode s s (mem_ball_self (by positivity))
  have hz : (0:ℝ) ∈ Icc 0 (e*g.D s) := ⟨le_rfl,by positivity⟩
  have h := d.formula s 0 hz
  simp only [lift,Complex.ofReal_zero,zero_mul,add_zero] at h
  have r := fadeRange (n:=g.n) (K:=d.K) (ρ:=d.rho) d.pl d.pg
  have f := frameCeiling (d.f s) _ (d.sx s) (d.cut s) _ ((d.pz s 0 hz).trans cap) r.1 r.2
  rw [doubled V t v.differentiableAt]
  change 2*‖deriv V (s:ℂ)‖ ≤ 2*speedC m M l*g.Y s/g.D s
  rw [v.deriv,norm_mul,norm_mul,Complex.norm_I,P.unit,mul_one,one_mul,h,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos g.pn,le_div_iff₀ pd]
  simp only [Balanced.Geometry.Y,Fintype.card_fin,d.link]
  have p := mul_le_mul_of_nonneg_left f (show 0 ≤ 2*g.n*g.D s by have := g.pn;positivity)
  have w := le_mul_of_one_le_left ((norm_nonneg _).trans f) (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n:=m))
  have j := mul_le_mul_of_nonneg_left w (show 0 ≤ 2*g.n*g.D s by have := g.pn;positivity)
  unfold Frame.S at *
  linarith only [p,j]
end Soft
