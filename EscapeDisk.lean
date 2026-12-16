module

public import Moment
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Complex Real Metric Filter Set
open scoped ComplexConjugate
noncomputable section
namespace Moment
variable {G : ℂ → ℂ} {s : ℝ}
theorem value (G : ℂ → ℂ) (s : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    density G s z = ((1-s^2)/‖z-(s:ℂ)‖^4)*(2*z.im*(G z).re) := by
  have E : z.re*z.re+z.im*z.im = 1 := by rw [←normSq_apply,←Complex.sq_norm,hz,one_pow]
  unfold density integrand
  rw [smul_eq_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.div_im,←Complex.sq_norm,norm_pow,←pow_mul]
  rw [←E]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,pow_two,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring
theorem upper (G : ℂ → ℂ) (s : ℝ) (hs : |s| ≤ 1/4) (z : ℂ) (hz : ‖z‖ = 1)
    {e : ℝ} (pe : 0 < e) (lb : -e ≤ z.im*(G z).re) :
    density G s z ≤ 4*density G 0 z + 8*e := by
  rw [value G s z hz,value G 0 z hz,Complex.ofReal_zero,sub_zero,hz]
  have low : 3/4 ≤ ‖z-(s:ℂ)‖ := by
    have h := norm_sub_norm_le z (s:ℂ)
    rw [hz,Complex.norm_real,Real.norm_eq_abs] at h;linarith
  have p : 0 < ‖z-(s:ℂ)‖ := by linarith
  have a : (1-s^2)/‖z-(s:ℂ)‖^4 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) low 4]
  have b : 0 ≤ (1-s^2)/‖z-(s:ℂ)‖^4 := div_nonneg
    (by nlinarith [sq_abs s,abs_nonneg s]) (by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ z.im*(G z).re+e by linarith),mul_nonneg b pe.le]
theorem affine (f : ℂ → ℝ) (cf : ContinuousOn f (sphere 0 1)) (e : ℝ) :
    ContinuousOn (fun z => 4 * f z + 8*e) (sphere 0 1) ∧
    circleAverage (fun z => 4 * f z + 8*e) 0 1 = 4*circleAverage f 0 1 + 8*e := by
  have v : ContinuousOn (fun z => (4:ℝ) • f z) (sphere 0 1) := cf.const_smul (4:ℝ)
  have vc : ContinuousOn (fun _ : ℂ => 8*e) (sphere 0 1) := continuousOn_const
  refine ⟨v.add vc,?_⟩
  have r := circleAverage_fun_add (v.circleIntegrable zero_le_one) (vc.circleIntegrable zero_le_one)
  rw [circleAverage_fun_smul,circleAverage_const] at r
  exact r
theorem dn (h : DiffContOnCl ℂ G (ball 0 1)) (hs : |s| < 1) :
    ContinuousOn (density G s) (sphere 0 1) := by
  have v : ContinuousOn (fun z => (integrand G s z).im) (sphere 0 1) :=
    continuous_im.comp_continuousOn (moving h hs)
  exact v.neg
theorem test (h : DiffContOnCl ℂ G (ball 0 1))
    (hs : |s| ≤ 1/4) {e : ℝ} (pe : 0 < e)
    (lb : ∀ z, ‖z‖ = 1 → -e ≤ z.im*(G z).re) :
    -(deriv G (s:ℂ)).im ≤ 4*(-(deriv G 0).im) + 8*e := by
  have p : |s| < 1 := by linarith
  have o : |(0:ℝ)| < 1 := by norm_num
  have u := dn h p
  obtain ⟨v,eq⟩ := affine _ (dn h o) e
  have cmp (z : ℂ) (hz : z ∈ sphere (0:ℂ) |(1:ℝ)|) : density G s z ≤ 4*density G 0 z+8*e := by
    have n : ‖z‖ = 1 := by simpa using hz
    exact upper G s hs z n pe (lb z n)
  have a := circleAverage_mono (u.circleIntegrable zero_le_one) (v.circleIntegrable zero_le_one) cmp
  rw [eq,moment h p,moment h o,Complex.ofReal_zero] at a
  exact a
theorem escape (h : DiffContOnCl ℂ G (ball 0 1))
    (sym : ∀ z, ‖z‖ = 1 → (G (conj z)).re = -(G z).re)
    (hs : |s| ≤ 1/4) {e : ℝ} (pe : 0 < e)
    (growth : 4*(-(deriv G 0).im) + 8*e < -(deriv G (s:ℂ)).im) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < z.im ∧ (G z).re < -e := by
  by_contra! no
  have lb (z : ℂ) (hz : ‖z‖ = 1) : -e ≤ z.im*(G z).re := by
    have ab := Complex.abs_im_le_norm z
    rw [hz,abs_le] at ab
    rcases lt_trichotomy 0 z.im with po|eq|ne
    · nlinarith [mul_le_mul_of_nonneg_left (no z hz po) po.le]
    · rw [←eq,zero_mul];linarith
    · have a := no (conj z) (by rwa [norm_conj]) (by rw [conj_im];linarith)
      rw [sym z hz] at a
      nlinarith [mul_le_mul_of_nonpos_left (show (G z).re ≤ e by linarith) ne.le]
  exact not_lt_of_ge (test h hs pe lb) growth
end Moment
