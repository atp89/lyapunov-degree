module

public import Fourier
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Set
noncomputable section
namespace Balanced

/-- Decrease along a vertical segment follows from the sign of the real
part of the local speed, even when the speed has a nonzero imaginary part. -/
theorem vertical {a b : ℝ} (hb : 0 ≤ b) (v U : ℝ → ℂ) (unit : ‖v 0‖ = 1)
    (der : ∀ t ∈ Icc 0 b, HasDerivAt v (-U t*v t) t)
    (speed : ∀ t ∈ Icc 0 b, a ≤ (U t).re) :
    ‖v b‖ ≤ exp (-(a*b)) := by
  let f := fun t => exp (2*a*t)*‖v t‖^2
  have hd (t) (ht : t ∈ Icc 0 b) :
      HasDerivAt f (2*exp (2*a*t)*‖v t‖^2*(a-(U t).re)) t := by
    have d := (der t ht).norm_sq
    rw [Complex.inner,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re] at d
    have g := ((hasDerivAt_id' t).const_mul (2*a)).exp.mul d
    convert g using 1
    simp
    ring
  have mono : AntitoneOn f (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (speed t (interior_subset ht)))
  have g : f b ≤ f 0 := mono ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  unfold f at g
  rw [unit,mul_zero,exp_zero,one_pow,mul_one] at g
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),←exp_add,show -(a*b) + -(a*b) = -(2*a*b) by ring,exp_neg]
  simpa only [mul_one] using (le_inv_mul_iff₀ (exp_pos _)).mpr g

theorem weight_identity (p J : ℕ) (e : 2*J=p+2) {r x h q : ℝ}
    (pr : 0 < r) (hx : |x| ≤ π) (pq : 0 < q) :
    shiftWeight p J (q*(r+|x|)) r x h =
      ((q:ℂ)^p * displaced r x h ^ J)⁻¹ := by
  have pc := (chord_bounds pr hx).1
  have pos : 0 < r + |x| := by positivity
  have a : baseWeight p J (q*(r+|x|)) r x = 1 / (q^p*chord r x^J) := by
    unfold baseWeight raw
    rw [div_pow,←pow_mul,e,pow_add,mul_pow]
    field_simp
  have nz : (chord r x:ℂ) ≠ 0 := by exact_mod_cast pc.ne'
  rw [shiftWeight,a,div_pow,inv_div]
  push_cast
  rw [one_div,mul_inv,div_eq_mul_inv,mul_assoc,←mul_assoc ((chord r x:ℂ)^J)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero J nz),one_mul,mul_inv]
end Balanced
