module

public import LiftDisk

@[expose] public section

open Real Metric
noncomputable section
namespace Collision
def phase (D : ℕ) (Q : ℝ → ℝ) (W : ℂ → ℂ) (t : ℝ) : ℂ :=
  circle t ^ D * (Q t : ℂ) * W (circle t)

/-- Disk data of the undamped profile. W is the analytic inverse square
in the conjugate convention where the disk coordinate is exp(i t). -/
structure Weight (G : ℝ → ℝ) (d : ℝ) (D : ℕ) (Q : ℝ → ℝ) (W : ℂ → ℂ) : Prop where
  pos : ∀ t, 0 < Q t
  period : Function.Periodic Q (2*π)
  der : ∀ t, HasDerivAt Q (-(D:ℝ)*(G t+d)*Q t) t
  disk : DiffContOnCl ℂ W (ball 0 1)
  unit : ∀ t, ‖phase D Q W t‖ = 1

theorem comparator {G Q : ℝ → ℝ} {d : ℝ} {D : ℕ} {W : ℂ → ℂ}
    (wt : Weight G d D Q W) (h : Hom G D false) :
    ∃ (q : ℝ → ℝ) (A : ℂ → ℂ), Function.Periodic q (2*π) ∧ Differentiable ℝ q ∧
      (∀ t, deriv q t ≤ D*d*q t) ∧ (∃ t, q t = 1) ∧
      DiffContOnCl ℂ A (ball 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → ‖A z‖ ≤ 1) ∧
      ∀ t, ‖phase D Q W t - A (circle t)‖ = 1-q t := by
  obtain ⟨u,sl,pu,dr⟩ := h
  have per : Function.Periodic u (2*π) := by
    obtain ⟨c,eq⟩ := sl.1
    intro t
    rw [eq,eq,cos_add_two_pi,sin_add_two_pi]
  let r := fun t => u t / Q t
  have pr (t) : 0 < r t := div_pos (pu t) (wt.pos t)
  have rp : Function.Periodic r (2*π) := per.div wt.period
  have rd (t) : HasDerivAt r
      ((deriv u t * Q t - u t * (-(D:ℝ)*(G t+d)*Q t)) / Q t ^ 2) t :=
    ((sl.2 t).hasDerivAt.div (wt.der t) (wt.pos t).ne')
  have ri : Differentiable ℝ r := fun t => (rd t).differentiableAt
  have pp : 0 < 2*π := by positivity
  obtain ⟨x,_,mx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr pp.le)
    (ri.continuous.continuousOn)
  let m := r x
  have pm : 0 < m := pr x
  have maxr (t) : r t ≤ m := by
    obtain ⟨k,⟨a,b⟩,_⟩ := existsUnique_add_zsmul_mem_Ico pp t 0
    rw [zero_add] at b
    rw [←rp.zsmul k t]
    exact mx ⟨a,b.le⟩
  let q := fun t => r t / m
  have uq (t) : q t ≤ 1 := (div_le_one pm).mpr (maxr t)
  obtain ⟨P,hP,hval⟩ := poly_lift sl
  let A := fun w => P w * W w / (m:ℂ)
  have ha : DiffContOnCl ℂ A (ball 0 1) :=
    ⟨(hP.differentiableOn.mul wt.disk.1).div_const _,(hP.continuous.continuousOn.mul wt.disk.2).div_const _⟩
  have val (t) : A (circle t) = phase D Q W t * q t := by
    simp only [A,hval,phase,q,r,Complex.ofReal_div]
    have hn : (Q t : ℂ) ≠ 0 := by exact_mod_cast (wt.pos t).ne'
    field_simp
  refine ⟨q,A,fun t => by simp only [q,rp t],ri.div_const _,?_,⟨x,div_self pm.ne'⟩,ha,?_,?_⟩
  · intro t
    rw [((rd t).div_const m).deriv]
    have ht := dr t
    change (D:ℝ)*G t*u t + deriv u t ≤ 0 at ht
    have pq := wt.pos t
    unfold q r
    field_simp
    linarith only [mul_nonpos_of_nonpos_of_nonneg ht pq.le, ht]
  · intro z hz
    refine disk_bound ha (fun t => ?_) hz
    rw [val,norm_mul,wt.unit,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos (pr t) pm)]
    exact uq t
  · intro t
    rw [val]
    have eq : phase D Q W t - phase D Q W t * q t = phase D Q W t * ((1-q t : ℝ):ℂ) := by
      push_cast
      ring
    rw [eq,norm_mul,wt.unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (uq t))]
end Collision
