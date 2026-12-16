module

public import WindowDisk
public import FullSpectrum
public import SoftLaw
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

open Real OneWindow Collision Metric Set Finset
open Balanced (L Geometry)
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {K e a T r : ℝ} {F V U : ℂ → ℂ}
theorem doubled (F : ℂ → ℂ) (t : ℝ) (h : DifferentiableAt ℂ F ((2*t:ℝ):ℂ)) :
    ‖deriv (restrict F) t‖ = 2*‖deriv F ((2*t:ℝ):ℂ)‖ := by
  have d := h.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul 2).ofReal_comp
  unfold Function.comp at d
  unfold restrict;rw [d.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num;ring
theorem slopeEstimate (h : Local g e F) (hs : small g e F) (pe : 0 < e) (t : ℝ) :
    ‖deriv (restrict F) t‖ ≤ (1/e)*‖restrict F t‖/g.D (2*t) := by
  let s := 2*t
  have pd := posD g s
  have p := mul_pos pe pd
  have w : closedBall (s:ℂ) (e*g.D s) ⊆ region g e s :=
    closedBall_subset_ball (by nlinarith)
  have hc := (h.2 s).differentiableAt (ball_mem_nhds _ (by positivity))
  have db := ((h.2 s).sub_const (F s)).diffContOnCl_ball w
  have q := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p db
    (C:=‖F s‖/2) (fun z hz => hs s z (w (sphere_subset_closedBall hz)))
  rw [(hc.hasDerivAt.sub_const (F s)).deriv] at q
  rw [doubled F t hc]
  apply (mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 2 by norm_num)).trans
  change 2*(‖F s‖/2/(e*g.D s)) ≤ 1/e*‖F s‖/g.D s
  field_simp;exact le_rfl
theorem rationalSpectrum (p : Phase g e a V U) (h : Narrow g e) (pk : 1 ≤ K) (j : Limits g e K T r) :
    Spectrum (win g K) (reflect (win g K)) V :=
  spectrum p (winWindow h pk) j (by intro s;simp [reflect]) (winTrace g K)
end Soft
