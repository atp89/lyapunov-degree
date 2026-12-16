module

public import TailDeriv

@[expose] public section

open Collision Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw.Tail
variable {m : ℕ} {r : Fin m → ℝ} {a : Fin m → ℕ → ℂ}
  {b : Fin m → Fin m → ℕ → ℂ} {η : Fin m → ℝ}
theorem sum_eval {r : ℝ} (pr : 0 < r) (x : Fin m → E) (t : ℝ) :
    eval r (∑ j, x j) t = ∑ j, eval r (x j) t := by
  suffices ∀ s : Finset (Fin m), eval r (∑ j ∈ s, x j) t = ∑ j ∈ s, eval r (x j) t from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simp [eval,wave,read]
  | @insert j u hj ih =>
    rw [sum_insert hj,sum_insert hj,←ih]
    unfold eval wave
    rw [←(series (read_sums pr (x j)).1 t).tsum_add
      (series (read_sums pr (∑ k ∈ u, x k)).1 t)]
    apply tsum_congr;intro i;simp [read,add_div,add_mul]
theorem sub_eval {r : ℝ} (pr : 0 < r) (x y : E) (t : ℝ) :
    eval r (-x-y) t = -eval r x t-eval r y t := by
  unfold eval wave
  rw [←tsum_neg,←(series (read_sums pr x).1 t).neg.tsum_sub (series (read_sums pr y).1 t)]
  apply tsum_congr;intro i;simp [read,sub_div,neg_div,sub_mul]
structure Rows (r η : Fin m → ℝ) (a : Fin m → ℕ → ℂ) (b : Fin m → Fin m → ℕ → ℂ) : Prop where
  pr : ∀ i, 0 < r i
  ga : ∀ i, Good (r i) (a i)
  gb : ∀ i j, Good (r i) (b i j)
  ca : ∀ i, data (r i) (a i) ≤ η i
  cb : ∀ i j, data (r i) (b i j) ≤ η i
namespace Rows
variable (R : Rows r η a b)
def next (x : Fin m → E) (i : Fin m) :=
  -pack (R.pr i) (R.ga i) - ∑ j, op (R.pr i) (R.pr j) (R.gb i j) (x j)
theorem seed (i) : ‖R.next 0 i‖ ≤ η i := by
  have t (j) : op (R.pr i) (R.pr j) (R.gb i j) 0 = 0 := by
    have e := op_sub (R.pr i) (R.pr j) (R.gb i j) 0 0
    simpa using e
  simp only [next,Pi.zero_apply,t,sum_const_zero,sub_zero,norm_neg,cost]
  exact R.ca i
theorem lip (x y : Fin m → E) (i) : ‖R.next x i - R.next y i‖ ≤ η i*(m*‖x-y‖) := by
  have k (j) : ‖op (R.pr i) (R.pr j) (R.gb i j) (x j-y j)‖ ≤ η i*‖x-y‖ := by
    apply (op_norm _ _ _ _).trans
    have nn := (norm_nonneg _).trans (R.seed i)
    exact mul_le_mul (R.cb i j) (norm_le_pi_norm (x-y) j) (norm_nonneg _) nn
  unfold next
  rw [sub_sub_sub_cancel_left,norm_sub_rev,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j : Fin m, η i*‖x-y‖)
  · apply sum_le_sum;intro j _;rw [←op_sub];exact k j
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact le_of_eq (by ring)
theorem value (x : Fin m → E) (i t) :
    eval (r i) (R.next x i) t = -wave (a i) t -
      ∑ j, wave (down (b i j) (read (r j) (x j))) t := by
  rw [next,sub_eval (R.pr i),sum_eval (R.pr i)]
  simp only [eval,op,unpack]
end Rows
end DegreeLaw.Tail
