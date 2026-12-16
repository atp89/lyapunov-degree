module

public import DiskPhase

@[expose] public section

open Real Collision Metric
noncomputable section
namespace Soft
def boost (r : ℝ) := r*√(1+r^2/4)
def pole (r : ℝ) := 1+r^2/2+boost r
def ratio (r y : ℝ) := circle y / ((pole r:ℂ)-circle y)
def gainAt (r y : ℝ) := boost r / Balanced.chord r y
theorem boost_le {r : ℝ} (pr : 0 < r) : r ≤ boost r :=
  le_mul_of_one_le_right pr.le (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r]))
theorem pole_gt {r : ℝ} (pr : 0 < r) : 1 < pole r := by
  unfold pole;nlinarith [boost_le pr]
theorem poleQuad (r : ℝ) : pole r ^ 2 - (2+r^2)*pole r + 1 = 0 := by
  have t : boost r ^2 = r^2*(1+r^2/4) := by
    unfold boost;rw [mul_pow,Real.sq_sqrt (by positivity)]
  unfold pole;linear_combination t
theorem radEq (r y : ℝ) :
    Complex.normSq ((pole r:ℂ)-circle y) = pole r*Balanced.chord r y := by
  rw [Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,circle_unit]
  have ce : (circle y).re = cos y := Complex.exp_ofReal_mul_I_re _
  simp [ce,Balanced.chord];linear_combination poleQuad r
theorem ratioLaw {r : ℝ} (pr : 0 < r) (y : ℝ) :
    (ratio r y).re = gainAt r y-1/2 ∧ (ratio r y).im = Ordered.K r y := by
  have pp := zero_lt_one.trans (pole_gt pr)
  have pc : 0 < Balanced.chord r y := by unfold Balanced.chord;nlinarith [cos_le_one y]
  have cc : (circle y).re = cos y := Complex.exp_ofReal_mul_I_re _
  have cs : (circle y).im = sin y := Complex.exp_ofReal_mul_I_im _
  unfold ratio gainAt Ordered.K
  rw [Complex.div_re,Complex.div_im,radEq]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,cc,cs]
  constructor
  · field_simp
    have e : pole r=1+r^2/2+boost r := rfl
    unfold Balanced.chord
    linear_combination -2*(sin_sq_add_cos_sq y) + 2*pole r*e - 2*poleQuad r
  · field_simp;ring
theorem gainFloor {r u h : ℝ} (pr : 0 < r) (ph : 0 ≤ h) (le : h ≤ r) :
    r/(r+|u|)^2 ≤ 2*gainAt r (u+h) := by
  have c := Real.one_sub_sq_div_two_le_cos (x:=u+h)
  have p : 0 < Balanced.chord r (u+h) := by unfold Balanced.chord;nlinarith [cos_le_one (u+h)]
  have q : Balanced.chord r (u+h) ≤ 2*(r+|u|)^2 := by
    unfold Balanced.chord
    have t : |u+h| ≤ r+|u| := by linarith [abs_add_le u h,abs_of_nonneg ph]
    have v := pow_le_pow_left₀ (abs_nonneg _) t 2
    rw [sq_abs] at v
    nlinarith [mul_nonneg pr.le (abs_nonneg u),sq_abs u]
  unfold gainAt
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul (boost_le pr) q p.le (pr.trans_le (boost_le pr)).le]
end Soft
