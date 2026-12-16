module

public import GlobalScale

@[expose] public section

open Real Collision Ordered Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
def factor (b : ℝ) (z : ℂ) : ℂ := (b:ℂ)^2+(1-b)*(2*(1-Complex.cos z))
theorem factor_real (b x a : ℝ) :
    factor b ((x:ℂ)-a) = (Ordered.base b (arc x a):ℂ) := by
  unfold arc center Ordered.base factor
  rw [cos_abs,Real.cos_add_int_mul_two_pi]
  push_cast;ring
theorem chord_real (x : ℝ) : ‖1-Complex.exp ((x:ℂ)*Complex.I)‖ ≤ |center x| := by
  have v : ‖1-Complex.exp ((x:ℂ)*Complex.I)‖^2 = 2*(1-cos x) := by
    rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm,
      norm_one,Complex.norm_exp_ofReal_mul_I]
    simp [Complex.exp_ofReal_mul_I_re];ring
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [v,sq_abs]
  have h := Real.one_sub_sq_div_two_le_cos (x:=center x)
  unfold center at *
  rw [Real.cos_add_int_mul_two_pi] at h;linarith
theorem chord_disk (x : ℝ) {z : ℂ} (h : ‖z‖ ≤ 1) :
    ‖1-Complex.exp (((x:ℂ)+z)*Complex.I)‖ ≤ |center x| + 2*‖z‖ := by
  rw [add_mul,Complex.exp_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp ((x:ℂ)*Complex.I)) _).trans
  apply add_le_add (chord_real x)
  have e : ‖z*Complex.I‖ = ‖z‖ := by rw [norm_mul,Complex.norm_I,mul_one]
  have c := Complex.norm_exp_sub_one_le (x:=z*Complex.I) (by rwa [e])
  rw [e,norm_sub_rev] at c
  rw [show Complex.exp ((x:ℂ)*Complex.I) - Complex.exp ((x:ℂ)*Complex.I)*Complex.exp (z*Complex.I) =
      Complex.exp ((x:ℂ)*Complex.I)*(1-Complex.exp (z*Complex.I)) by ring,norm_mul,
    Complex.norm_exp_ofReal_mul_I,one_mul]
  exact c
theorem factor_bound {b : ℝ} (bn : 0 ≤ b) (bo : b ≤ 1) (x a : ℝ) {z : ℂ} (h : ‖z‖ ≤ 1) :
    ‖factor b ((x:ℂ)+z-a)‖ ≤ (b+arc x a+2*‖z‖)^2 := by
  have id : factor b ((x:ℂ)+z-a) = (b:ℂ)^2+((1-b:ℝ):ℂ)*
      ((1-Complex.exp (((↑(x-a):ℂ)+z)*Complex.I))*(1-Complex.exp (((↑(a-x):ℂ)+(-z))*Complex.I))) := by
    let w := ((x:ℂ)+z-a)*Complex.I
    have e : Complex.exp w*Complex.exp (-w)=1 := by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    unfold factor
    unfold Complex.cos
    rw [neg_mul]
    push_cast
    rw [show ((x:ℂ)-a+z)*Complex.I = w by unfold w;ring,
      show ((a:ℂ)-x+ -z)*Complex.I = -w by unfold w;ring]
    change _ + _ * (2*(1-(Complex.exp w+Complex.exp (-w))/2)) = _
    linear_combination ((b:ℂ)-1)*e
  rw [id]
  apply (norm_add_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bn,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-b)]
  have l := chord_disk (x-a) h
  have r := chord_disk (a-x) (z:=-z) (by rwa [norm_neg])
  rw [norm_neg] at r
  change _ ≤ arc a x+_ at r
  rw [arc_symm] at r
  have u := mul_le_mul l r (norm_nonneg _) (by positivity)
  apply (add_le_add (le_refl (b^2)) ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (show 1-b ≤ 1 by linarith)).trans u)).trans
  unfold arc
  nlinarith [mul_nonneg bn (abs_nonneg (center (x-a))),mul_nonneg bn (norm_nonneg z)]
end DegreeLaw
