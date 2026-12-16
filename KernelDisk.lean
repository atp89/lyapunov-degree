module

public import Payment

@[expose] public section

open Real Collision Metric Finset DegreeLaw
open Balanced (L Geometry chord)
noncomputable section
namespace Soft
def kernel (r : ℝ) (z : ℂ) := Complex.sin z/((r:ℂ)^2+2*(1-Complex.cos z))
theorem poleDistance {r : ℝ} (pr : 0 < r) (y : ℝ) :
    chord r y ≤ ‖(pole r:ℂ)-circle y‖^2 := by
  rw [Complex.sq_norm,radEq]
  exact le_mul_of_one_le_left (by unfold chord;nlinarith [cos_le_one y]) (pole_gt pr).le
theorem reachPole {r x s h D : ℝ} (pr : 0 < r) (ph : 0 ≤ h) (le : h ≤ r)
    (pd : 0 < D) (small : D ≤ r+DegreeLaw.arc s x) :
    D^2 ≤ 4*L*chord r (s-x+h) := by
  have t := DegreeLaw.arc_tri s (x-h) x
  have u := DegreeLaw.arc_le (x-h) x
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ph] at u
  have hc := Balanced.chord_bounds pr (DegreeLaw.principal (s-x+h))
  have eq : chord r (DegreeLaw.center (s-x+h)) = chord r (s-x+h) := by
    unfold chord DegreeLaw.center;rw [cos_add_int_mul_two_pi]
  rw [eq] at hc
  unfold DegreeLaw.arc at t
  rw [show s-(x-h)=s-x+h by ring] at t
  have d : D ≤ 2*(r+|DegreeLaw.center (s-x+h)|) := by
    unfold DegreeLaw.arc at small u;linarith [abs_nonneg (DegreeLaw.center (s-x+h))]
  nlinarith only [pow_le_pow_left₀ pd.le d 2,hc.2.2]
theorem avoid {z : ℂ} {r y D e : ℝ} (pr : 0 < r) (pd : 0 < D)
    (low : D^2 ≤ 4*L*chord r y) (hz : ‖z-y‖ < 2*e*D)
    (cap : 2*e*D ≤ 1) (tiny : 64*L*e^2 ≤ 1) :
    (pole r:ℂ)-tone z ≠ 0 := by
  intro eq
  have a := (toneChange (hz.le.trans cap)).trans_lt (mul_lt_mul_of_pos_left hz (by norm_num))
  have b := poleDistance pr y
  rw [sub_eq_zero.mp eq] at b
  have v := pow_lt_pow_left₀ a (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  have pl : 0 < L := by unfold L;positivity
  linarith only [low,mul_lt_mul_of_pos_left (b.trans_lt v) pl,mul_le_mul_of_nonneg_right tiny (sq_nonneg D)]
private theorem algebra (a b p r : ℂ) (quad : p^2-(2+r^2)*p+1=0) (eq : a*b=1) :
    (p-a)*(p-b)=p*(r^2+2*(1-(a+b)/2)) := by linear_combination quad+eq
theorem denomForm (z : ℂ) (r : ℝ) :
    ((pole r:ℂ)-tone z)*((pole r:ℂ)-tone (-z)) =
      (pole r:ℂ)*((r:ℂ)^2+2*(1-Complex.cos z)) := by
  have quad := congrArg Complex.ofReal (poleQuad r)
  push_cast at quad
  have eq : tone z*tone (-z)=1 := by
    unfold tone;rw [←Complex.exp_add,show z*Complex.I + -z*Complex.I = 0 by ring,Complex.exp_zero]
  exact algebra _ _ _ _ quad eq
theorem kerDiff {z : ℂ} {r : ℝ} (p : (r:ℂ)^2+2*(1-Complex.cos z) ≠ 0) :
    DifferentiableAt ℂ (kernel r) z := by
  have d1 : DifferentiableAt ℂ Complex.sin z := by fun_prop
  have d2 : DifferentiableAt ℂ (fun t => (r:ℂ)^2+2*(1-Complex.cos t)) z := by fun_prop
  exact d1.div d2 p
theorem kernelOK {z : ℂ} {r y D e : ℝ} (pr : 0 < r) (pd : 0 < D)
    (low : D^2 ≤ 4*L*chord r y) (hz : ‖z-y‖ < 2*e*D)
    (cap : 2*e*D ≤ 1) (tiny : 64*L*e^2 ≤ 1) : DifferentiableAt ℂ (kernel r) z := by
  have hp := avoid pr pd low hz cap tiny
  have hm := avoid (z:=-z) (y:=-y) pr pd (by simpa [chord] using low)
    (by rw [Complex.ofReal_neg,neg_sub_neg,norm_sub_rev];exact hz) cap tiny
  have form := denomForm z r
  apply kerDiff
  intro h;rw [h,mul_zero] at form;exact mul_ne_zero hp hm form
end Soft
