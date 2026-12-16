module

public import Header

@[expose] public section

open Real
noncomputable section
namespace Collision
def scale (s d : ℝ) := if s=0 then d⁻¹ else log (1+s/d)/s

variable {B s d x : ℝ}
theorem base (hs : 0 ≤ s) (hd : 0 < d) :
    1 ≤ scale s d * (d+s) := by
  rcases hs.eq_or_lt with h|h
  · subst s; simp [scale,hd.ne']
  have p := one_sub_inv_le_log_of_pos (show 0 < 1+s/d by positivity)
  have e : 1 - (1+s/d)⁻¹ = s/(d+s) := by field_simp; ring
  rw [e] at p
  rw [scale, ite_eq_right h.ne']
  have q := (div_le_iff₀ (by positivity : 0 < d+s)).mp p
  rw [div_mul_eq_mul_div, le_div_iff₀ h, one_mul]
  exact q

theorem lower (hb : 1 ≤ B) (hs : 0 ≤ s) (hd : 0 < d) (hx : 0 ≤ x)
    (bound : exp (-(B*(x*s))) / B ≤ x*d) :
    scale s d ≤ 2*B*x := by
  have bp : 0 < B := by linarith
  rw [exp_neg, div_le_iff₀ bp, inv_eq_one_div, div_le_iff₀ (exp_pos _)] at bound
  rcases hs.eq_or_lt with h|h
  · subst s
    simp only [mul_zero, exp_zero, mul_one] at bound
    rw [scale, ite_eq_left rfl,inv_eq_one_div,div_le_iff₀ hd]
    nlinarith
  rw [scale,ite_eq_right h.ne',div_le_iff₀ h,log_le_iff_le_exp (by positivity)]
  let u := B*(x*s)
  have q : s/d ≤ u*exp u := by
    rw [div_le_iff₀ hd]
    have w := mul_le_mul_of_nonneg_left bound h.le
    unfold u
    convert w using 1 <;> ring
  have r := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos u).le
  have p : 1 ≤ exp u := one_le_exp (by unfold u; positivity)
  rw [show 2*B*x*s=u+u by unfold u; ring,exp_add]
  linarith

theorem upper (hb : 1 ≤ B) (hs : 0 ≤ s) (hd : 0 < d)
    (h : 2*B*scale s d ≤ x) :
    B*exp (-(x*s/B)) < x*d := by
  have bp : 0 < B := by linarith
  rcases hs.eq_or_lt with e|e
  · subst s
    simp only [scale, ite_true, mul_zero, zero_div, neg_zero, exp_zero, mul_one] at *
    rw [← div_eq_mul_inv,div_le_iff₀ hd] at h
    linarith
  have g : log (1+s/d) ≤ x*s/B := by
    rw [scale,ite_eq_right e.ne',← mul_div_assoc, div_le_iff₀ e] at h
    rw [le_div_iff₀ bp]
    nlinarith [log_pos (show 1 < 1+s/d by simp; positivity)]
  have t := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg g)) bp.le
  rw [exp_neg (log _), exp_log (by positivity : 0 < 1+s/d)] at t
  refine lt_of_le_of_lt t ?_
  have eq : B * (1+s/d)⁻¹ = (B*d)/(d+s) := by field_simp
  rw [eq,div_lt_iff₀ (by positivity : 0 < d+s)]
  have p := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d+s)
  have q := mul_le_mul_of_nonneg_left (base hs hd) (by positivity : 0 ≤ 2*B)
  have u : B < x*(d+s) := by linarith
  nlinarith [mul_lt_mul_of_pos_right u hd]
end Collision
