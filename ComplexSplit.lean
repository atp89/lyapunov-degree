module

public import Projection

@[expose] public section

open Finset Real MeasureTheory
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]

theorem complex_split (p : ℕ) {A d u : ι → ℝ} {w : ι → ℂ}
    (pa : ∀ i, 0 < A i) (pd : ∀ i, 0 < d i) {K : ℝ} (pk : 0 ≤ K)
    (lo : ∀ k, raw p (A k) (d k) ≤ u k)
    (hi : ∀ k, u k ≤ K * raw p (A k) (d k))
    (perturb : ∀ k, ‖w k - (u k:ℂ)‖ ≤ u k/2) (i : ι) :
    (∑ k, w k) ≠ 0 ∧ ‖w i / ∑ k, w k‖ ≤ 3*K*splitWeight p A d i := by
  let Z := ∑ k, raw p (A k) (d k)
  have rp (k) : 0 < raw p (A k) (d k) := by
    have := pa k
    have := pd k
    unfold raw
    positivity
  have : Nonempty ι := ⟨i⟩
  have zp : 0 < Z := sum_pos (fun k _ => rp k) univ_nonempty
  have low (k) : raw p (A k) (d k) ≤ 2*(w k).re := by
    have t := Complex.re_le_norm ((u k:ℂ) - w k)
    rw [norm_sub_rev,Complex.sub_re,Complex.ofReal_re] at t
    linarith [lo k,perturb k]
  have s : Z ≤ 2*‖∑ k, w k‖ := by
    apply (sum_le_sum (s:=univ) (fun k _ => low k)).trans
    rw [←mul_sum,←Complex.re_sum]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
  have den : 0 < ‖∑ k, w k‖ := by linarith
  have up : ‖w i‖ ≤ (3*K)*raw p (A i) (d i)/2 := by
    have y := norm_add_le (w i - (u i:ℂ)) (u i:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((rp i).trans_le (lo i))] at y
    linarith only [y,hi i,perturb i]
  refine ⟨norm_pos_iff.mp den,?_⟩
  rw [norm_div]
  unfold splitWeight
  rw [←mul_div_assoc,div_le_div_iff₀ den zp]
  have aux := mul_le_mul_of_nonneg_left s
    (mul_nonneg (show 0 ≤ 3*K by positivity) (rp i).le)
  linarith only [aux,mul_le_mul_of_nonneg_right up zp.le]

theorem split_amplitude (p : ℕ) {A d u : ι → ℝ} {w : ι → ℂ}
    (pa : ∀ i, 0 < A i) (pd : ∀ i, 0 < d i) {K : ℝ} (pk : 0 ≤ K)
    (lo : ∀ k, raw p (A k) (d k) ≤ u k)
    (hi : ∀ k, u k ≤ K * raw p (A k) (d k))
    (perturb : ∀ k, ‖w k - (u k:ℂ)‖ ≤ u k/2) (i : ι)
    {μ C c Y : ℝ} {B : ℂ} (pm : 0 < μ)
    (unweighted : ‖B‖ ≤ C*(A i/μ)^p*exp (-(2*c*Y))) :
    μ^p * ‖(w i / ∑ k, w k)*B‖ ≤
      3*K*C*splitWeight p A d i*A i^p*exp (-(2*c*Y)) := by
  rw [norm_mul]
  have h := (complex_split p pa pd pk lo hi perturb i).2
  have t := mul_le_mul h unweighted (norm_nonneg _) ((norm_nonneg _).trans h)
  apply (mul_le_mul_of_nonneg_left t (pow_nonneg pm.le p)).trans
  rw [div_pow]
  exact le_of_eq (by field_simp)
end Balanced
