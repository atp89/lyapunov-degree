module

public import LiftDisk
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

open Real Metric
open scoped ComplexConjugate
noncomputable section
namespace Collision

theorem drop_constant {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (ball 0 1)) :
    DiffContOnCl ℂ (dslope f 0) (ball 0 1) := by
  have b : ball (0:ℂ) 1 ∈ nhds 0 := ball_mem_nhds _ one_pos
  exact ⟨(Complex.differentiableOn_dslope b).mpr h.1,
    (continuousOn_dslope (Filter.mem_of_superset b subset_closure)).mpr
      ⟨h.2,h.1.differentiableAt b⟩⟩

/-- A real trace of a holomorphic disk function is constant. -/
theorem real_boundary {f : ℂ → ℂ} (h : DiffContOnCl ℂ f (ball 0 1))
    (hr : ∀ z, ‖z‖ = 1 → (f z).im = 0) :
    ∀ z, ‖z‖ = 1 → f z = f 0 := by
  let e := fun z => Complex.exp (-((f z - f 0)*(f z - conj (f 0))))
  have he : DiffContOnCl ℂ e (ball 0 1) := by
    constructor
    · exact (((h.1.sub_const _).mul (h.1.sub_const _)).neg).cexp
    · exact (((h.2.sub continuousOn_const).mul (h.2.sub continuousOn_const)).neg).cexp
  have val (z) (hz : ‖z‖ = 1) : ‖e z‖ = exp (-‖f z - f 0‖^2) := by
    have r : conj (f z) = f z := by apply Complex.ext <;> simp [hr z hz]
    have q := Complex.mul_conj (f z-f 0)
    rw [map_sub,r,Complex.normSq_eq_norm_sq] at q
    unfold e
    rw [Complex.norm_exp,q,Complex.neg_re,Complex.ofReal_re]
  have ez : ‖e 0‖ = 1 := by simp [e]
  have mx : IsMaxOn (norm ∘ e) (ball 0 1) 0 := by
    intro z hz
    change ‖e z‖ ≤ ‖e 0‖
    rw [ez]
    apply disk_bound he
    · intro t
      rw [val _ (circle_unit _),exp_le_one_iff]
      exact neg_nonpos.mpr (sq_nonneg _)
    · rw [mem_ball,dist_zero_right] at hz
      exact hz.le
  intro z hz
  have same : ‖e z‖ = ‖e 0‖ := Complex.norm_eqOn_closedBall_of_isMaxOn he mx
    (show z ∈ closedBall (0:ℂ) 1 by simpa [mem_closedBall] using hz.le)
  rw [ez,val z hz,exp_eq_one_iff,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
    norm_eq_zero,sub_eq_zero] at same
  exact same
end Collision
