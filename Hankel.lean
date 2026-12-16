module

public import ModesLaw

@[expose] public section

open Collision Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw.Tail
variable {r s : ℝ} {a f : ℕ → ℂ}
def tail (a : ℕ → ℂ) (j i : ℕ) := a (i+j+1)
theorem small_tail (ha : Summable (fun i => ‖a i‖)) (j : ℕ) :
    Summable (fun i => ‖tail a j i‖) ∧ normed (tail a j) ≤ normed a := by
  let l := fun i : ℕ => i+j+1
  have inj : Function.Injective l := by intro i k h;unfold l at h;omega
  have v := ha.comp_injective inj
  exact ⟨v,v.tsum_le_tsum_of_inj l inj (fun _ _ => norm_nonneg _) (fun _ => le_rfl) ha⟩
theorem matrix_sum (ha : Summable (fun i => ‖a i‖)) (hf : Summable (fun i => ‖f i‖))
    (t : ℝ) :
    wave (down a f) t = ∑' j, wave (tail a j) t * conj (f j) := by
  let b := fun (j i : ℕ) => (tail a j i * neg t i)*conj (f j)
  have col (j) : Summable (fun i => ‖b j i‖) ∧ ∑' i, ‖b j i‖ ≤ normed a * ‖f j‖ := by
    simp only [b,norm_mul,unit,mul_one,Complex.norm_conj,tsum_mul_right]
    exact ⟨(small_tail ha j).1.mul_right _,mul_le_mul_of_nonneg_right (small_tail ha j).2 (norm_nonneg _)⟩
  have cols := Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => norm_nonneg (b j i))
    (fun j => (col j).2) (hf.mul_left _)
  have allb : Summable (Function.uncurry b) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (f:=fun ji : ℕ × ℕ => ‖b ji.1 ji.2‖)
      (fun _ => norm_nonneg _)).mpr ⟨fun j => (col j).1,cols⟩
  calc
    _ = ∑' i, ∑' j, b j i := by
      unfold wave down;apply tsum_congr;intro i
      rw [←tsum_mul_right];apply tsum_congr;intro j;unfold b tail;ring
    _ = ∑' j, ∑' i, b j i := allb.tsum_comm
    _ = _ := by simp only [b,tsum_mul_right,wave]
theorem residual {B : ℝ → ℂ} (ha : Summable (fun i => ‖a i‖)) (hf : Summable (fun i => ‖f i‖))
    (an : AnalyticTrace (fun t => B t-wave a t)) {C : ℝ} (hb : ∀ t, ‖B t‖ ≤ C) :
    AnalyticTrace (fun t => B t*conj (wave f t)-wave (down a f) t) := by
  let u := fun j t => (B t*(diskArg t)^(j+1) - wave (tail a j) t)*conj (f j)
  have anj (j) : AnalyticTrace (u j) := by
    have e : tail a j = fun i => a (i+(j+1)) := by ext i;unfold tail;rw [Nat.add_assoc]
    unfold u;rw [e]
    exact (shift_trace ha an (j+1)).mul (const_trace _)
  have le (j t) : ‖u j t‖ ≤ (C+normed a)*‖f j‖ := by
    unfold u;rw [norm_mul,Complex.norm_conj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_pow,arg_unit,one_pow,mul_one]
    exact add_le_add (hb _) ((magnitude (small_tail ha j).1 t).trans (small_tail ha j).2)
  have eq (t) : B t*conj (wave f t)-wave (down a f) t = ∑' j, u j t := by
    rw [matrix_sum ha hf]
    have h1 := (series hf t).mapL Complex.conjCLE.toContinuousLinearMap
    have g1 : Summable (fun j => B t*conj (f j*neg t j)) := h1.mul_left (B t)
    have g2 : Summable (fun j => wave (tail a j) t * conj (f j)) := by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.mul_left (normed a))
      intro j
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right ((magnitude (small_tail ha j).1 t).trans
        (small_tail ha j).2) (norm_nonneg _)
    rw [wave,Complex.conj_tsum,←tsum_mul_left,←g1.tsum_sub g2]
    apply tsum_congr;intro j
    simp only [neg,u,map_mul,map_pow,starRingEnd_self_apply];ring
  simp_rw [eq]
  exact trace_tsum anj (hf.mul_left _) le
end DegreeLaw.Tail
