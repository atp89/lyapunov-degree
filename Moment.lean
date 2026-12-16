module

public import Mathlib.Analysis.Complex.Poisson
public import Header

@[expose] public section

open Complex Real Metric Filter Set
open scoped Topology
noncomputable section
namespace Moment
def integrand (G : ℂ → ℂ) (s : ℝ) (z : ℂ) := (2*z/(z-(s:ℂ))^2) • ((G z).re:ℂ)
def density (G : ℂ → ℂ) (s : ℝ) (z : ℂ) := -(integrand G s z).im
variable {G : ℂ → ℂ} {s : ℝ}
theorem boundary (h : DiffContOnCl ℂ G (ball 0 1)) :
    ContinuousOn G (sphere 0 1) := by
  apply h.2.mono
  exact sphere_subset_closedBall.trans (closure_ball (x:=(0:ℂ)) (by norm_num : (1:ℝ) ≠ 0)).symm.subset
theorem moving (h : DiffContOnCl ℂ G (ball 0 1)) (hs : |s| < 1) :
    ContinuousOn (integrand G s) (sphere 0 1) := by
  have g := boundary h
  have nz : ∀ z ∈ sphere (0:ℂ) 1, (z-(s:ℂ))^2 ≠ 0 := by
    intro z hz
    apply pow_ne_zero;rw [sub_ne_zero]
    rintro rfl
    simp at hz
    linarith
  have a : ContinuousOn (fun z : ℂ => 2*z) (sphere 0 1) := by fun_prop
  have b : ContinuousOn (fun z : ℂ => (z-(s:ℂ))^2) (sphere 0 1) := by fun_prop
  have c : ContinuousOn (fun z => ((G z).re:ℂ)) (sphere 0 1) := continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn g)
  exact (a.div b nz).mul c
theorem moment (h : DiffContOnCl ℂ G (ball 0 1)) (hs : |s| < 1) :
    circleAverage (density G s) 0 1 = -(deriv G (s:ℂ)).im := by
  let g := fun z => (G z).re
  let H := fun w => circleAverage (fun z => herglotzRieszKernel 0 w z • (g z:ℂ)) 0 1
  have b := boundary h
  have gc : ContinuousOn g (sphere 0 1) := continuous_re.comp_continuousOn b
  have eq (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : (H w).re = (G w).re := by
    have ns : w ∉ sphere (0:ℂ) |(1:ℝ)| := by
      rw [abs_one];exact ne_of_lt (mem_ball.mp hw)
    have kc := continuousOn_herglotzRieszKernel_sphere ns
    rw [abs_one] at kc
    have ci := ((continuous_re.comp_continuousOn kc).smul b).circleIntegrable zero_le_one
    have eq1 := Complex.reCLM.circleAverage_comp_comm ci
    rw [h.circleAverage_re_herglotzRieszKernel_smul hw] at eq1
    unfold H
    rw [re_circleAverage_herglotzRieszKernel_smul (gc.circleIntegrable zero_le_one) ns]
    simp [g,Function.comp_def] at eq1 ⊢
    exact eq1
  have sb : (s:ℂ) ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using hs
  have ns : (s:ℂ) ∉ sphere (0:ℂ) |(1:ℝ)| := by rw [abs_one];exact ne_of_lt (mem_ball.mp sb)
  have hc : HasDerivAt H (circleAverage (integrand G s) 0 1) (s:ℂ) :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul
      ((continuous_ofReal.comp_continuousOn gc).circleIntegrable zero_le_one) ns
  let line := fun w : ℂ => (s:ℂ)+w*I
  have hd : HasDerivAt line I ((0:ℝ):ℂ) := by
    simpa [line] using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const I).const_add (s:ℂ))
  have start : line ((0:ℝ):ℂ) = s := by simp [line]
  have cg := (h.1.differentiableAt (isOpen_ball.mem_nhds sb)).hasDerivAt
  have hu := (HasDerivAt.comp ((0:ℝ):ℂ) (show HasDerivAt H (circleAverage (integrand G s) 0 1) (line ((0:ℝ):ℂ)) by rw [start];exact hc) hd).real_of_complex
  have gu := (HasDerivAt.comp ((0:ℝ):ℂ) (show HasDerivAt G (deriv G (s:ℂ)) (line ((0:ℝ):ℂ)) by rw [start];exact cg) hd).real_of_complex
  have co : Continuous (fun t : ℝ => line (t:ℂ)) := by unfold line;fun_prop
  have localEq : (fun t : ℝ => (H (line t)).re) =ᶠ[𝓝 0] (fun t : ℝ => (G (line t)).re) := by
    filter_upwards [co.continuousAt.eventually (isOpen_ball.eventually_mem
      (show line ((0:ℝ):ℂ) ∈ ball (0:ℂ) 1 by rw [start];exact sb))] with t ht
    exact eq _ ht
  have v := (hu.congr_of_eventuallyEq localEq.symm).unique gu
  rw [mul_I_re,mul_I_re] at v
  have ci := (moving h hs).circleIntegrable zero_le_one
  have e := Complex.imCLM.circleAverage_comp_comm ci
  rw [←v]
  have id : density G s = fun z => (-1:ℝ) • (Complex.imCLM ∘ integrand G s) z := by ext;simp [density]
  rw [id]
  rw [circleAverage_fun_smul,e]
  simp
end Moment
