module

public import SplitBridge

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e r : ℝ} {F : ℂ → ℂ}
def moment (F β : ℂ → ℂ) (k : ℕ) := ∫ s in (0:ℝ)..2*π, normal*F s*β s^k
theorem lineCont (h : Local g e F) {y : ℝ} (hy : ∀ s, |y| < 2*e*g.D s) :
    Continuous (fun t => F (lift t y)) := by
  apply continuous_iff_continuousAt.mpr;intro s
  have b : lift s y ∈ region g e s := by
    rw [region,mem_ball,dist_eq_norm,lift,add_sub_cancel_left,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hy s
  exact ((h.2 s).differentiableAt (isOpen_ball.mem_nhds b)).continuousAt.comp (f:=fun t => lift t y)
    (show Continuous (fun t => lift t y) by unfold lift;fun_prop).continuousAt
theorem realCont (h : Local g e F) (pe : 0 < e) : Continuous (fun s : ℝ => F s) := by
  simpa [lift] using lineCont h (y:=0) (fun s => by rw [abs_zero]; have := posD g s;positivity)
theorem stripSummable (h : Local g e F) (pe : 0 < e)
    (β : ℂ → ℂ) (pb : Function.Periodic β ((2*π:ℝ):ℂ)) (db : Differentiable ℂ β)
    {y t : ℝ} (hy : ∀ s, |y| < 2*e*g.D s) (pt : 0 ≤ t) (st : t < 1)
    (nb : ∀ s : ℝ, ‖β (lift s y)‖ = t) :
    Summable (fun k => ‖moment F β k‖) := by
  have p : 0 ≤ 2*π := by positivity
  have low := lineCont h hy
  have top := realCont h pe
  have lc : Continuous (fun s => lift s y) := by unfold lift;fun_prop
  have hc : Continuous (fun s => normal*F (lift s y)) := continuous_const.mul low
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_bound_of_continuousOn hc.continuousOn
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one pt st).mul_left (B*|2*π-0|))
  intro k
  let f := fun z => normal * F z * β z^k
  have per : Function.Periodic f ((2*π:ℝ):ℂ) := by intro z;simp only [f,h.1 z,pb z]
  have ends : lift (2*π) y = lift 0 y + ((2*π:ℝ):ℂ) := by unfold lift; rw [Complex.ofReal_zero,zero_add,add_comm]
  have dh (s : ℝ) : HasDerivAt (fun t => lift t y) 1 s := by
    simpa [lift] using ((hasDerivAt_id' s).ofReal_comp.add_const ((y:ℂ)*Complex.I))
  have patch (s : ℝ) : ‖lift s y - s‖ < 2*e*g.D s := by
    rw [lift,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hy s
  have up : Continuous (fun s : ℝ => f s) :=
    (continuous_const.mul top).mul ((db.continuous.comp Complex.continuous_ofReal).pow k)
  have dn : Continuous (fun s => f (lift s y)*1) :=
    (hc.mul ((db.continuous.comp lc).pow k)).mul continuous_const
  have mv := Balanced.move p f _ _ per ends lc
    (fun s _ => (dh s).hasDerivWithinAt)
    (fun s _ => ⟨_,patch s,((h.2 s).const_mul normal).mul (db.pow k).differentiableOn⟩)
    (up.intervalIntegrable _ _) (dn.intervalIntegrable _ _)
  change moment F β k = _ at mv
  rw [mv,show B*|2*π-0| *t^k = B*t^k*|2*π-0| by ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le p] at hx
  simp only [mul_one,f,norm_mul _ (β _ ^ k), norm_pow,nb]
  exact mul_le_mul_of_nonneg_right (hB x (Ioc_subset_Icc_self hx)) (pow_nonneg pt _)
end Soft
