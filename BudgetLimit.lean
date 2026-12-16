module

public import OrderedFlow

@[expose] public section

open Real OneWindow Balanced
noncomputable section
namespace Soft
variable {m : ℕ} {a e C A L K T γ b : ℝ}
theorem small_at {X c : ℝ} (_px : 0 ≤ X) (pc : 0 < c) (pb : 0 < b) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → X*exp (-(c*K)) ≤ b := by
  refine ⟨max 1 (X/b/c),le_max_left _ _,?_⟩
  intro K h
  have cmp := (div_le_iff₀ pc).mp ((le_max_right _ _).trans h)
  have he : X/b ≤ exp (c*K) := by linarith [Real.add_one_le_exp (c*K)]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm b]
  exact (div_le_iff₀ pb).mp he
theorem priceScale (m : ℕ) (C e a T K : ℝ) :
    price m C e a T = price m C e a K * exp (-(rate m e a*(T-K))) := by
  unfold price budget fee toll
  have h : exp (-(rate m e a*T)) = exp (-(rate m e a*K))*exp (-(rate m e a*(T-K))) := by
    rw [←exp_add]; congr 1;ring
  rw [h];ring
theorem reserveLimit (pc : 0 < C) (pe : 0 < e) (pa : 0 < a) (pL : 0 ≤ L)
    (pA : 0 ≤ A) (pb : 0 < b) (hm : 1 ≤ (m:ℝ)) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ T : ℝ, K ≤ T →
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ rate m e a →
      price m C e a T ≤ 1/8 ∧
      4*price m C e a T*(L*m) ≤ 1/2 ∧
      L*(4*price m C e a T*(2*A+1)) ≤ b*exp (-(γ*(T-K))) := by
  have lp : 0 < Balanced.L := by unfold Balanced.L;positivity
  have pm : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have c : 0 < rate m e a := by unfold rate thin scale;positivity
  have pr (x : ℝ) : 0 ≤ price m C e a x := by unfold price budget fee toll cost;positivity
  let δ := min (1/8) (min ((1/2)/(1+4*L*m)) (b/(1+4*L*(2*A+1))))
  have pd : 0 < δ := by unfold δ;positivity
  obtain ⟨K₀,h₀,lim⟩ := small_at (pr 0) c pd
  refine ⟨K₀,h₀,?_⟩
  intro K h T kt γ pg cg
  have z : price m C e a K ≤ δ := by
    rw [priceScale m C e a K 0,sub_zero];exact lim K h
  have v : price m C e a T ≤ price m C e a K * exp (-(γ*(T-K))) := by
    rw [priceScale m C e a T K]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right cg (sub_nonneg.mpr kt)))) (pr _)
  have small := (v.trans (mul_le_of_le_one_right (pr _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg pg (sub_nonneg.mpr kt)))))).trans z
  simp only [δ,le_min_iff] at z small
  have f := (le_div_iff₀ (by positivity : 0 < 1+4*L*m)).mp small.2.1
  have j := (le_div_iff₀ (by positivity : 0 < 1+4*L*(2*A+1))).mp z.2.2
  have k : L*(4*price m C e a K*(2*A+1)) ≤ b := by linarith only [j,pr K]
  refine ⟨small.1,by linarith only [f,pr T],?_⟩
  have y := mul_le_mul_of_nonneg_right k (exp_pos (-(γ*(T-K)))).le
  linarith only [y,mul_le_mul_of_nonneg_left v (show 0 ≤ L*4*(2*A+1) by positivity)]
end Soft
