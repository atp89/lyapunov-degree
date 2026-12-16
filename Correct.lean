module

public import Header
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

open scoped NNReal
open Real
noncomputable section
namespace Collision
variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, CompleteSpace (E i)]

/-- Corrections in different complete normed groups. The block estimates are
the interface to the analytic projection bounds. -/
theorem solve (F : (∀ i, E i) → (∀ i, E i)) (η : ι → ℝ) (m : ℝ)
    (pm : 0 < m) (small : ∀ i, m*η i ≤ 1/2)
    (seed : ∀ i, ‖F 0 i‖ ≤ η i)
    (diff : ∀ x y i, ‖F x i - F y i‖ ≤ η i * (m*‖x-y‖)) :
    ∃ x, F x = x ∧ (∀ i, ‖x i‖ ≤ 2*η i) ∧ ∀ y, F y = y → y=x := by
  let k : ℝ≥0 := ⟨1/2, by norm_num⟩
  have ctr : ContractingWith k F := by
    refine ⟨by change (1:ℝ)/2 < 1; norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    change ‖F x - F y‖ ≤ (1/2:ℝ)*‖x-y‖
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (diff x y i).trans
    linarith only [mul_le_mul_of_nonneg_right (small i) (norm_nonneg (x-y))]
  let x := ContractingWith.fixedPoint F ctr
  have fx : F x = x := ctr.fixedPoint_isFixedPt
  have sm : ‖F 0‖ ≤ (1/2)/m := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (seed i).trans
    rw [le_div_iff₀ pm,mul_comm]
    exact small i
  have bound : m*‖x‖ ≤ 1 := by
    have d := ctr.dist_fixedPoint_le 0
    rw [dist_zero_left,dist_zero_left] at d
    change ‖x‖ ≤ ‖F 0‖ / (1 - 1/2) at d
    have v := (le_div_iff₀ pm).mp sm
    norm_num at d
    nlinarith [mul_le_mul_of_nonneg_left d pm.le]
  refine ⟨x,fx,?_,fun y h => ctr.fixedPoint_unique' (show Function.IsFixedPt F y from h) fx⟩
  intro i
  have d := diff x 0 i
  rw [fx,sub_zero] at d
  have nn := (norm_nonneg _).trans (seed i)
  have aux := norm_add_le (x i - F 0 i) (F 0 i)
  rw [sub_add_cancel] at aux
  nlinarith [seed i,mul_le_mul_of_nonneg_left bound nn]

/-- Comparison used to absorb differentiated corrections by the Poisson budget. -/
theorem absorption (A a b K T μ : ℝ) (p : ℕ)
    (ha : 0 ≤ a) (hle : a ≤ b) (hA : 0 ≤ A) (hk : A ≤ K) (hp : 0 ≤ K) (ht : K ≤ T)
    (hm : 1 ≤ μ) :
    A * exp (-(b*T)) / μ^p ≤ K * exp (-(a*(T-K))) := by
  have r := one_le_pow₀ hm (n:=p)
  apply (div_le_self (by positivity) r).trans
  apply mul_le_mul hk _ (exp_pos _).le hp
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hle (hp.trans ht)]
end Collision
