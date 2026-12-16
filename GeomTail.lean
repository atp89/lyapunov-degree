module

public import Header
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Real
noncomputable section
namespace Collision
/-- Uniform geometric estimate for the weighted positive projection
on a contour of depth D. The zero term is harmless for D at most one. -/
theorem geometric_budget {D r : ℝ} (hd : 0 < D) (du : D ≤ 1) (hr : 0 ≤ r) :
    Summable (fun k : ℕ => (1+r*k)*exp (-D)^k) ∧
    ∑' k : ℕ, (1+r*k)*exp (-D)^k ≤ (2+4*(r/D))/D := by
  let q := exp (-D)
  have qp : 0 < q := exp_pos _
  have lt : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have n : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_pos qp]
  have s := (hasSum_geometric_of_norm_lt_one n).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one n).mul_left r)
  have hs : HasSum (fun k : ℕ => (1+r*k)*exp (-D)^k)
      ((1-q)⁻¹ + r*(q/(1-q)^2)) := by
    convert s using 1
    funext k
    unfold q
    ring
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq]
  have dn : 0 < 1-q := by linarith
  have cmp : (1-q)⁻¹ ≤ 2/D := by
    rw [inv_eq_one_div,div_le_div_iff₀ dn hd]
    have b : q*(D+1) ≤ 1 := by
      unfold q
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      exact add_one_le_exp D
    nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (2:ℝ) by norm_num)]
  have w : q/(1-q)^2 ≤ (2/D)^2 := by
    rw [div_eq_mul_inv,←inv_pow]
    exact (mul_le_of_le_one_left (by positivity) lt.le).trans (pow_le_pow_left₀ (by positivity) cmp _)
  apply (add_le_add cmp (mul_le_mul_of_nonneg_left w hr)).trans
  exact le_of_eq (by field_simp; ring)
end Collision
