module

public import Fourier
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

open Set Metric MeasureTheory Filter
noncomputable section
namespace Balanced
def line (f : ℂ → ℂ) (z w : ℂ) :=
  ∫ u in (0:ℝ)..1, f (z+(u:ℂ)*(w-z))*(w-z)

private theorem local_line {f F : ℂ → ℂ} {a z w : ℂ} {r : ℝ}
    (h : ∀ b ∈ ball a r, HasDerivAt F (f b) b)
    (co : ContinuousOn f (ball a r)) (hz : z ∈ ball a r) (hw : w ∈ ball a r) :
    line f z w = F w-F z := by
  let γ := fun u : ℝ => z+(u:ℂ)*(w-z)
  have path : MapsTo γ (uIcc 0 1) (ball a r) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simpa [γ,Complex.real_smul] using (convex_ball a r).add_smul_sub_mem hz hw hu
  have int : IntervalIntegrable (fun u => f (γ u)*(w-z)) volume 0 1 :=
    ((co.comp (show ContinuousOn γ (uIcc 0 1) by unfold γ;fun_prop) path).mul
      continuousOn_const).intervalIntegrable
  have hγ (u) : HasDerivAt γ (w-z) u := by
    simpa [γ] using (((hasDerivAt_id' u).ofReal_comp.mul_const (w-z)).const_add z)
  have val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F ∘ γ) (fun u hu => (h _ (path hu)).comp u (hγ u)) int
  simpa [line,γ] using val

/-- Deform on overlapping disks by integrating the connecting segment.
The curve needs only right derivatives, including at ties of local radii. -/
theorem move {P : ℝ} (p : 0 ≤ P) (f : ℂ → ℂ) (γ v : ℝ → ℂ)
    (per : Function.Periodic f (P:ℂ)) (endpt : γ P = γ 0 + P)
    (cont : Continuous γ) (der : ∀ t ∈ Ioo 0 P, HasDerivWithinAt γ (v t) (Ioi t) t)
    (patch : ∀ t ∈ Icc 0 P, ∃ r : ℝ, ‖γ t - t‖ < r ∧ DifferentiableOn ℂ f (ball (t:ℂ) r))
    (top : IntervalIntegrable (fun t : ℝ => f t) volume 0 P)
    (low : IntervalIntegrable (fun t : ℝ => f (γ t)*v t) volume 0 P) :
    (∫ t in (0:ℝ)..P, f t) = ∫ t in (0:ℝ)..P, f (γ t)*v t := by
  let G := fun t : ℝ => line f t (γ t)
  have ep : G P = G 0 := by
    unfold G line
    apply intervalIntegral.integral_congr
    intro u _
    rw [endpt]
    simp only [Complex.ofReal_zero,sub_zero,add_sub_cancel_right,zero_add]
    rw [add_comm,per]
  have loc (t) (ht : t ∈ Icc 0 P) :
      ∃ F : ℂ → ℂ, HasDerivAt F (f (γ t)) (γ t) ∧ HasDerivAt F (f t) (t:ℂ) ∧
        G =ᶠ[nhds t] (F ∘ γ) - (fun y : ℝ => F y) := by
    obtain ⟨r,lt,df⟩ := patch t ht
    obtain ⟨F,hF⟩ := df.isExactOn_ball
    have a : γ t ∈ ball (t:ℂ) r := by rwa [mem_ball,dist_eq_norm]
    have b : (t:ℂ) ∈ ball (t:ℂ) r := mem_ball_self ((norm_nonneg _).trans_lt lt)
    refine ⟨F,hF _ a,hF _ b,?_⟩
    filter_upwards [cont.continuousAt.eventually_mem (isOpen_ball.mem_nhds a),
      Complex.continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds b)] with y hy by'
    exact local_line hF df.continuousOn by' hy
  have gc : ContinuousOn G (Icc 0 P) := by
    intro t ht
    obtain ⟨F,a,b,eq⟩ := loc t ht
    exact (((a.continuousAt.comp cont.continuousAt).sub
      b.comp_ofReal.continuousAt).congr eq.symm).continuousWithinAt
  have gd (t) (ht : t ∈ Ioo 0 P) :
      HasDerivWithinAt G (f (γ t)*v t-f t) (Ioi t) t := by
    obtain ⟨F,a,b,eq⟩ := loc t (Ioo_subset_Icc_self ht)
    exact ((a.comp_hasDerivWithinAt t (der t ht)).sub b.comp_ofReal.hasDerivWithinAt).congr_of_eventuallyEq
      (eq.filter_mono nhdsWithin_le_nhds) eq.eq_of_nhds
  have result := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le p gc gd (low.sub top)
  rw [intervalIntegral.integral_sub low top,ep,sub_self] at result
  exact (sub_eq_zero.mp result).symm
end Balanced
