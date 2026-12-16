module

public import Traces

@[expose] public section

open Real Cubic
noncomputable section
namespace Collision
/-- Uniform in the damping and valid at each candidate degree. -/
theorem critical_estimates :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → Estimates (critical d) 0 d B := by
  obtain ⟨l,h,lp,hp,law⟩ := power_law (1/2) (by norm_num) (by norm_num)
  let B := 40+40/l+2*h
  have large : 40 ≤ B := by unfold B; linarith [show 0 < 40/l by positivity]
  have pb : 0 < B := by linarith
  have high : 2*h ≤ B := by unfold B; linarith [show 0 < 40/l by positivity]
  have low : 40/l ≤ B := by unfold B; linarith
  have test (k : ℕ) (z : ℝ) (hk : 40 ≤ k) (hz : 0 < z) :
      (Weak (2*k) 2 z → l ≤ (k*z)^8) ∧ (h < (k*z)^8 → PositiveWeak (2*k) 2 z) := by
    have e := law k 0 2 0 z hk (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
    simp only [zero_add,zero_pow (by decide : 3 ≠ 0),add_zero] at e
    have a := alternative (by norm_num : (0:ℝ) < 2) k z (by omega) hz
    constructor
    · intro w
      apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
      linarith only [e.2 (a.1 w)]
    · intro b
      apply a.2
      intro o
      linarith only [e.1 o,mul_lt_mul_of_pos_right b (show 0 < z^2 by positivity)]
  refine ⟨B,by linarith,?_⟩
  intro d hd hu
  unfold Estimates
  simp only [mul_zero,zero_div,neg_zero,exp_zero,mul_one]
  constructor
  · intro n hn w
    have u := power_form _ 40 _ _ (critical_weak w)
    rw [show 40*(2*n) = 2*(40*n) by ring] at u
    have x := (test (40*n) d (by omega) hd).1 u
    push_cast at x
    by_cases sm : 40*(n:ℝ)*d ≤ 1
    · have y := pow_le_pow_of_le_one (by positivity) sm (by decide : 1 ≤ 8)
      rw [pow_one] at y
      have m := (div_le_iff₀ lp).mp low
      rw [div_le_iff₀ pb]
      linarith only [m,mul_le_mul_of_nonneg_right (x.trans y) pb.le]
    · rw [div_le_iff₀ pb]
      linarith only [sm,mul_le_mul_of_nonneg_left large (show 0 ≤ (n:ℝ)*d by positivity)]
  · intro n hn b
    have sz : (40:ℝ) ≤ n := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
    apply critical_strict hd (by omega)
    apply (test n (d/2) (by exact_mod_cast sz) (by positivity)).2
    have ge : 1 ≤ (n:ℝ)*(d/2) := by linarith
    have y := pow_le_pow_right₀ ge (by decide : 1 ≤ 8)
    rw [pow_one] at y
    linarith
end Collision
