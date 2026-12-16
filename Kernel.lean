module

public import Stable

@[expose] public section

open Real
noncomputable section
namespace Balanced
def den (r x h : ℝ) : ℂ :=
  1 - ((1-r:ℝ):ℂ) * Complex.exp ((x:ℂ)*Complex.I+(h:ℂ))

theorem den_bounds {r x h : ℝ} (pr : 0 < r) (sr : r ≤ 1) (hx : |x| ≤ π)
    (sh : |h| ≤ 1) (sm : 4*(1+π)*|h| ≤ r+|x|) :
    r+|x| ≤ 2*(1+π)*‖den r x h‖ ∧ ‖den r x h‖ ≤ 3*(r+|x|) := by
  let z := Complex.exp ((x:ℂ)*Complex.I)
  let a := ((1-r:ℝ):ℂ)*z
  let y := 1-a
  have zn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have an : ‖a‖ = 1-r := by
    unfold a
    rw [norm_mul,zn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have yn : r ≤ ‖y‖ := by
    have := norm_sub_norm_le (1:ℂ) a
    rw [norm_one,an] at this
    unfold y
    linarith
  have e : ‖z-1‖^2 = 2*(1-cos x) := by
    rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,zn]
    simp [z,Complex.exp_ofReal_mul_I_re]
    ring
  have hi : ‖z-1‖ ≤ |x| := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=x),sq_abs x,abs_nonneg x]
  have lo : 2*|x| ≤ π*‖z-1‖ := by
    have a1 := cos_le_one_sub_mul_cos_sq hx
    have a2 : 2/π^2*x^2 ≤ 1-cos x := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at a2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs,e]
    linarith
  have gap : ‖z-a‖ = r := by
    rw [show z-a=(r:ℂ)*z by unfold a; push_cast;ring,norm_mul,zn,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr]
  have t := norm_sub_le (z-a) (1-a)
  rw [sub_sub_sub_cancel_right,gap] at t
  change _ ≤ r + ‖y‖ at t
  have bot : r+|x| ≤ (1+π)*‖y‖ := by
    nlinarith [mul_le_mul_of_nonneg_left t pi_pos.le, mul_le_mul_of_nonneg_left yn pi_pos.le]
  have top : ‖y‖ ≤ r+|x| := by
    have q := norm_sub_le (z-a) (z-1)
    rw [sub_sub_sub_cancel_left,gap] at q
    unfold y
    linarith
  have changeDen : ‖y-den r x h‖ ≤ 2*|h| := by
    have q := Complex.norm_exp_sub_one_le (x:=(h:ℂ)) (by simpa using sh)
    rw [Complex.norm_real,Real.norm_eq_abs] at q
    have id : y-den r x h = a*(Complex.exp (h:ℂ)-1) := by
      unfold y den a z
      rw [Complex.exp_add]
      ring
    rw [id,norm_mul,an]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-r ≤ 1)).trans q
  have w := (norm_sub_norm_le y (den r x h)).trans changeDen
  have w' := norm_sub_norm_le (den r x h) y
  rw [norm_sub_rev (den r x h) y] at w'
  constructor
  · linarith [mul_le_mul_of_nonneg_left w (show 0 ≤ 1+π by positivity)]
  · nlinarith [mul_nonneg pi_pos.le (abs_nonneg h),abs_nonneg h]
end Balanced
