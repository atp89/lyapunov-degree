module

public import Header
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open Real Set
noncomputable section
namespace Collision
-- A quantitative two-constants principle. H is the analytic multiplier
-- whose real part separates the small arc from the other sides.
theorem propagation {U : Set ℂ} (bound : Bornology.IsBounded U)
    (F H : ℂ → ℂ) (hf : DiffContOnCl ℂ F U) (hh : DiffContOnCl ℂ H U)
    (a b c p : ℝ) (ab : 0 ≤ a+b)
    (sides : ∀ z ∈ frontier U,
      (‖F z‖ ≤ exp (-a) ∧ (H z).re ≤ 1) ∨ (‖F z‖ ≤ exp b ∧ (H z).re ≤ 0))
    (z : ℂ) (hz : z ∈ closure U) (hi : exp (-c) ≤ ‖F z‖) (hp : p ≤ (H z).re) :
    (a+b)*p ≤ b+c := by
  let W := fun x => F x * Complex.exp (((a+b:ℝ):ℂ) * H x)
  have hc : DiffContOnCl ℂ W U := by
    constructor
    · exact hf.1.mul ((hh.1.const_mul _).cexp)
    · exact hf.2.mul ((hh.2.const_mul _).cexp)
  have eq (x : ℂ) : ‖W x‖ = ‖F x‖ * exp ((a+b)*(H x).re) := by
    simp [W,Complex.norm_exp,Complex.mul_re]
  have bd (x : ℂ) (hx : x ∈ frontier U) : ‖W x‖ ≤ exp b := by
    rw [eq]
    rcases sides x hx with ⟨le,t⟩|⟨le,t⟩
    · apply (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      nlinarith
    · apply (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      nlinarith
  have res := Complex.norm_le_of_forall_mem_frontier_norm_le bound hc bd hz
  rw [eq] at res
  have h := (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans res
  rw [←exp_add,exp_le_exp] at h
  nlinarith

theorem error_floor {U : Set ℂ} (bound : Bornology.IsBounded U)
    (F H : ℂ → ℂ) (hf : DiffContOnCl ℂ F U) (hh : DiffContOnCl ℂ H U)
    (ε b c p : ℝ) (he : 0 < ε) (hb : 0 ≤ b) (hC : 0 ≤ c) (pp : 0 < p)
    (sides : ∀ z ∈ frontier U,
      (‖F z‖ ≤ ε ∧ (H z).re ≤ 1) ∨ (‖F z‖ ≤ exp b ∧ (H z).re ≤ 0))
    (z : ℂ) (hz : z ∈ closure U) (hi : exp (-c) ≤ ‖F z‖) (hp : p ≤ (H z).re) :
    exp (-((b+c)/p)) ≤ ε := by
  by_cases q : 1 ≤ ε
  · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans q
  have hn := Real.log_nonpos he.le (le_of_not_ge q)
  have h := propagation bound F H hf hh (-log ε) b c p (by linarith)
    (by simpa [exp_log he] using sides) z hz hi hp
  rw [← Real.le_log_iff_exp_le he]
  rw [neg_le, le_div_iff₀ pp]
  nlinarith
end Collision
