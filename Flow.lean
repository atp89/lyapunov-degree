module

public import MomentWave

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Pulse
variable {μ : Measure ℝ} {a b : ℕ → ℂ}
theorem tail_product (A : Source μ b) {M : ℝ → ℝ} (mi : Integrable M μ)
    (dom : ∀ s, A.E s ≤ M s) (t u : ℝ) {l : ℝ} (pl : 0 ≤ l)
    (gap : ∀ s, l ≤ ‖1-A.z s*pt t‖) {f : ℕ → ℂ} (hf : Summable fun j => ‖f j‖) :
    l*‖wave (down b f) u-wave (down b f) t‖ ≤ (‖pt u-pt t‖ * ∫ s, M s ∂μ) * normed f := by
  have hb : Summable fun i => ‖b i‖ := A.finite.of_norm_bounded fun k => by
    rw [A.moment,norm_norm];exact norm_integral_le_integral_norm _
  have g (v : ℝ) : Summable (fun j => wave (tail b j) v*conj (f j)) := by
    apply (hf.mul_left (normed b)).of_norm_bounded;intro j
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right ((magnitude (small_tail hb j).1 v).trans
      (small_tail hb j).2) (norm_nonneg _)
  let c := ‖pt u-pt t‖ * ∫ s, M s ∂μ
  have h (j : ℕ) :
      ‖l • (wave (tail b j) u*conj (f j)-wave (tail b j) t*conj (f j))‖ ≤ c*‖f j‖ := by
    rw [norm_smul,Real.norm_of_nonneg pl,←sub_mul,norm_mul,Complex.norm_conj,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((A.shift j).transport mi (fun s => (A.shift_le j s).trans (dom s)) t u pl gap) (norm_nonneg _)
  rw [matrix_sum hb hf,matrix_sum hb hf,←(g u).tsum_sub (g t),
    ←Real.norm_of_nonneg pl,←norm_smul,←((g u).sub (g t)).tsum_const_smul]
  have summ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (hf.mul_left c)
  apply (norm_tsum_le_tsum_norm summ).trans
  simpa only [tsum_mul_left,normed,c] using summ.tsum_le_tsum h (hf.mul_left c)

theorem speed {t l B : ℝ} {f : ℝ → ℂ} (h : DifferentiableAt ℝ f t)
    (sec : ∀ u, l*‖f u-f t‖ ≤ ‖pt u-pt t‖*B) :
    l * ‖deriv f t‖ ≤ 2*B := by
  obtain ⟨v,hv,nv⟩ := vel t
  have p : HasDerivAt pt (conj v) t := hv.star
  rw [←nv,←Complex.norm_conj v]
  apply le_of_tendsto_of_tendsto (h.hasDerivAt.tendsto_slope_zero.norm.const_mul l)
    (p.tendsto_slope_zero.norm.mul_const B)
  apply Eventually.of_forall; intro s
  dsimp only
  rw [norm_smul,norm_smul,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sec _) (norm_nonneg _)
end Pulse
namespace Pulse
variable {μ : Measure ℝ} {a b : ℕ → ℂ}
theorem fixedSlope (A : Source μ a) (B : Source μ b)
    {M : ℝ → ℝ} (mi : Integrable M μ)
    (domA : ∀ s, A.E s ≤ M s) (domB : ∀ s, B.E s ≤ M s)
    (t : ℝ) {l : ℝ} (pl : 0 ≤ l)
    (gapA : ∀ s, l ≤ ‖1-A.z s*pt t‖) (gapB : ∀ s, l ≤ ‖1-B.z s*pt t‖)
    {r η : ℝ} (R : Rows (R0 r) (J η) (U0 a) (U1 b)) (x : Fin 1 → DegreeLaw.E) (fx : R.next x=x) :
    l*‖deriv (eval r (x 0)) t‖ ≤ 2*((∫ s, M s ∂μ)*(1+‖x 0‖)) := by
  have pos : 0 < r := R.pr 0
  obtain ⟨_,df,_⟩ := (evalD pos (x 0) t).2
  obtain ⟨hf,cf⟩ := read_sums pos (x 0)
  have eg (u : ℝ) : eval r (x 0) u = -wave a u-wave (down b (read r (x 0))) u := by
    have e := R.value x 0 u
    rw [fx] at e
    simpa [Fin.sum_univ_one,U0,U1,R0] using e
  apply speed df.differentiableAt
  intro u
  let w := wave (down b (read r (x 0)))
  rw [eg,eg,show -wave a u-w u-(-wave a t-w t) = -((wave a u-wave a t)+(w u-w t)) by ring,norm_neg]
  have mn : 0 ≤ ∫ s, M s ∂μ := by
    apply integral_nonneg; intro s
    apply le_trans _ (domA s)
    exact mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (sub_nonneg.mpr (A.inside s).le))
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) pl).trans
  rw [mul_add]
  apply (add_le_add (A.transport mi domA t u pl gapA)
    (tail_product B mi domB t u pl gapB hf)).trans
  rw [←mul_assoc,mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cf (by positivity))
end Pulse
