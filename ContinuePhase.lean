module

public import PhaseFlow

@[expose] public section

open MeasureTheory Real OneWindow Balanced Set Metric Filter Topology
noncomputable section
namespace Soft
-- Reuse the local segment argument from the private lemma of Deform.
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
def extend (v : ℝ → ℂ) (U : ℂ → ℂ) (z : ℂ) :=
  v z.re * Complex.exp (line (fun t => Complex.I*U t) z.re z)
theorem realEq (v : ℝ → ℂ) (U : ℂ → ℂ) (x : ℝ) : extend v U x = v x := by
  simp [extend,line]
theorem perExt {v : ℝ → ℂ} {U : ℂ → ℂ} {P : ℝ}
    (p : Function.Periodic v P) (q : Function.Periodic U (P:ℂ)) :
    Function.Periodic (extend v U) (P:ℂ) := by
  intro z
  simp only [extend,Complex.add_re,Complex.ofReal_re,p z.re,Complex.ofReal_add]
  congr 2
  unfold line
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [add_sub_add_right_eq_sub,add_right_comm _ (P:ℂ),q]
theorem odeExt {v : ℝ → ℂ} {U : ℂ → ℂ} {s r : ℝ}
    (ode : ∀ t : ℝ, HasDerivAt v (Complex.I*U t*v t) t)
    (du : DifferentiableOn ℂ U (ball (s:ℂ) r)) (pr : 0 < r)
    {z : ℂ} (hz : z ∈ ball (s:ℂ) r) :
    HasDerivAt (extend v U) (Complex.I*U z*extend v U z) z := by
  let f := fun t => Complex.I*U t
  have df : DifferentiableOn ℂ f (ball (s:ℂ) r) := by unfold f;fun_prop
  obtain ⟨F,hF⟩ := df.isExactOn_ball
  have emb (x : ℝ) (hx : x ∈ ball s r) : (x:ℂ) ∈ ball (s:ℂ) r := by rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,←dist_eq_norm];exact hx
  let h := fun x : ℝ => v x * Complex.exp (-F x)
  have flat (x : ℝ) (hx : x ∈ ball s r) : HasDerivAt h 0 x := by
    have d := (ode x).mul (hF _ (emb x hx)).comp_ofReal.neg.cexp
    convert d using 1
    unfold f;ring
  have same (x : ℝ) (hx : x ∈ ball s r) : h x = h s :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
      (show DifferentiableOn ℝ h (ball s r) from
        fun t ht => (flat t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (flat t ht).deriv) hx (mem_ball_self pr)
  have form : extend v U =ᶠ[𝓝 z] fun w => h s * Complex.exp (F w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hr : w.re ∈ ball s r := by
      rw [mem_ball,Real.dist_eq]
      have h := Complex.abs_re_le_norm (w-(s:ℂ))
      rw [Complex.sub_re,Complex.ofReal_re] at h
      rw [mem_ball,dist_eq_norm] at hw
      exact h.trans_lt hw
    change v w.re * Complex.exp (line f w.re w) = _
    rw [local_line hF df.continuousOn (emb _ hr) hw,←same w.re hr]
    unfold h;rw [mul_assoc,←Complex.exp_add];congr 2;ring
  have D := ((hF z hz).cexp.const_mul (h s)).congr_of_eventuallyEq form
  convert D using 1
  rw [form.eq_of_nhds];unfold f;ring

variable {m : ℕ} {g : Geometry (Fin m)} {e a : ℝ} {U : ℂ → ℂ} {v : ℝ → ℂ}
theorem continuation (pe : 0 < e) (pa : 0 < a) (hv : Function.Periodic v (2*π))
    (unit : ∀ t, ‖v t‖=1) (realODE : ∀ s : ℝ, HasDerivAt v (Complex.I*U s*v s) s)
    (hU : Local g e U)
    (floor : ∀ s y, y ∈ Icc 0 (e*g.D s) → a*g.Y s ≤ (U (lift s y)).re*g.D s) :
    Phase g e a (extend v U) U := by
  refine ⟨pe,pa,perExt hv hU.1,fun t => by rw [realEq,unit],?_,floor⟩
  intro s z h
  have d := posD g s
  exact odeExt realODE (hU.2 s) (by positivity) h
end Soft
