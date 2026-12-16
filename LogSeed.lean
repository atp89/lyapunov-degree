module

public import PoleLaw
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

open Real Collision Metric Finset DegreeLaw
noncomputable section
namespace Soft
variable {m : ℕ} (a h r : Fin m → ℝ) (q k : ℝ) (n : ℕ) {Y : ℂ → ℂ}
def shift (i : Fin m) := circle (h i-a i)
def poleLog (i : Fin m) (z : ℂ) := Complex.log ((pole (r i):ℂ)-shift a h i*z)
def modY (Y : ℂ → ℂ) (z : ℂ) :=
  (n:ℂ)*Y z+Complex.I*(k:ℂ)*∑ i, (q:ℂ)^i.val * poleLog a h r i z
def corr (s : ℝ) := ∑ i, q^i.val * Ordered.K (r i) (s-a i+h i)
def gains (s : ℝ) := ∑ i, q^i.val * gainAt (r i) (s-a i+h i)
def charge (q : ℝ) (m : ℕ) := ∑ i : Fin m, q^i.val * (1/2:ℝ)
theorem logD (pr : ∀ i, 0 < r i) (i : Fin m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (poleLog a h r i) (-shift a h i/((pole (r i):ℂ)-shift a h i*z)) z := by
  have sm : (pole (r i):ℂ)-shift a h i*z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr;left
    rw [Complex.sub_re,Complex.ofReal_re,sub_pos]
    apply (Complex.re_le_norm _).trans_lt
    rw [norm_mul,shift,circle_unit,one_mul];exact hz.trans_lt (pole_gt (pr i))
  have d := (((hasDerivAt_id' z).const_mul (shift a h i)).const_sub (pole (r i):ℂ)).clog sm
  rw [mul_one] at d;exact d
def polarSum (z : ℂ) := ∑ i, (q:ℂ)^i.val * (-shift a h i/((pole (r i):ℂ)-shift a h i*z))
theorem modD (pr : ∀ i, 0 < r i) (hy : Disk Y) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (modY a h r q k n Y) ((n:ℂ)*deriv Y z+Complex.I*(k:ℂ)*polarSum a h r q z) z := by
  have d := hy z (by rwa [mem_closedBall,dist_zero_right])
  apply (d.hasDerivAt.const_mul (n:ℂ)).add
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  exact (logD a h r pr i hz).const_mul _
theorem modDisk (pr : ∀ i, 0 < r i) (hy : Disk Y) :
    Disk (modY a h r q k n Y) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  exact (modD a h r q k n pr hy hz).differentiableAt
theorem polarEq (s : ℝ) :
    circle s * polarSum a h r q (circle s) =
      -(∑ i, (q:ℂ)^i.val * ratio (r i) (s-a i+h i)) := by
  unfold polarSum;rw [mul_sum,←sum_neg_distrib];apply sum_congr rfl
  intro i _
  have f : shift a h i*circle s = circle (s-a i+h i) := by
    unfold shift circle;rw [←Complex.exp_add];congr 1;push_cast;ring
  unfold ratio;rw [←f];ring
theorem modDv (pr : ∀ i, 0 < r i) (hy : Disk Y) (s : ℝ) :
    dv (modY a h r q k n Y) s =
    (n:ℂ)*dv Y s-Complex.I*(k:ℂ)*(∑ i, (q:ℂ)^i.val * ratio (r i) (s-a i+h i)) := by
  change circle s*deriv (modY a h r q k n Y) (circle s) = (n:ℂ)*(circle s*deriv Y (circle s)) - _
  rw [(modD a h r q k n pr hy (circle_unit s).le).deriv]
  linear_combination Complex.I*(k:ℂ)*polarEq a h r q s
theorem coordinates (pr : ∀ i, 0 < r i) (hy : Disk Y) (s : ℝ) :
    (dv (modY a h r q k n Y) s).re = n*(dv Y s).re+k*corr a h r q s ∧
    (dv (modY a h r q k n Y) s).im = n*(dv Y s).im+k*charge q m-k*gains a h r q s := by
  rw [modDv a h r q k n pr hy]
  have v (i : Fin m) := ratioLaw (pr i) (s-a i+h i)
  have f (i : Fin m) := (v i).1
  have g (i : Fin m) := (v i).2
  simp only [←Complex.ofReal_pow,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_sum,Complex.im_sum,Complex.natCast_re,Complex.natCast_im,
    zero_mul,one_mul,sub_zero,add_zero,zero_add,f,g,corr,gains,charge,mul_sub,sum_sub_distrib]
  constructor <;> ring
end Soft
