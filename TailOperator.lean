module

public import Construction

@[expose] public section

open scoped ComplexConjugate
noncomputable section
namespace Collision
/-- Index zero represents the first positive frequency. -/
def down (a f : ℕ → ℂ) (i : ℕ) := ∑' j, a (i+j+1) * conj (f j)


private theorem exchange (b : ℕ → ℕ → ℝ) (bp : ∀ j i, 0 ≤ b j i) (f : ℕ → ℝ)
    (hf : Summable f) (C : ℝ)
    (col : ∀ j, Summable (b j) ∧ ∑' i, b j i ≤ C*f j) :
    (∀ i, Summable (fun j => b j i)) ∧ Summable (fun i => ∑' j, b j i) ∧
    ∑' i, ∑' j, b j i ≤ C * ∑' j, f j := by
  have cols : Summable (fun j => ∑' i, b j i) := Summable.of_nonneg_of_le (fun j => tsum_nonneg (bp j))
    (fun j => (col j).2) (hf.mul_left C)
  have allb : Summable (Function.uncurry b) :=
    (summable_prod_of_nonneg (f:=Function.uncurry b) (fun x => bp x.1 x.2)).mpr ⟨fun j => (col j).1,cols⟩
  have row (i) : Summable (fun j => b j i) := allb.comp_injective
    (show Function.Injective (fun j => (j,i)) from fun _ _ h => congrArg Prod.fst h)
  have rows : Summable (fun i => ∑' j, b j i) :=
    (allb.comp_injective (show Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ)
      from Prod.swap_injective)).prod
  refine ⟨row,rows,?_⟩
  rw [allb.tsum_comm,←tsum_mul_left]
  exact cols.tsum_le_tsum (fun j => (col j).2) (hf.mul_left _)

/-- Infinite weighted Hankel estimate. The input need only have
summable absolute coefficients. The output inherits the kernel weight. -/
theorem down_bound (w : ℕ → ℝ) (hw : Monotone w) (one : ∀ i, 1 ≤ w i)
    (a f : ℕ → ℂ) (ha : Summable (fun i => w i * ‖a i‖))
    (hf : Summable (fun j => ‖f j‖)) :
    (∀ i, Summable (fun j => ‖a (i+j+1)*conj (f j)‖)) ∧
    Summable (fun i => w i * ‖down a f i‖) ∧
    ∑' i, w i * ‖down a f i‖ ≤ (∑' i, w i * ‖a i‖) * ∑' j, ‖f j‖ := by
  let c := fun i => w i * ‖a i‖
  let b := fun j i => w i * ‖a (i+j+1)*conj (f j)‖
  have wp (i) : 0 ≤ w i := zero_le_one.trans (one i)
  have cp (i) : 0 ≤ c i := mul_nonneg (wp i) (norm_nonneg _)
  have bp (j i) : 0 ≤ b j i := mul_nonneg (wp i) (norm_nonneg _)
  have col (j) : Summable (b j) ∧ ∑' i, b j i ≤ (∑' i, c i)*‖f j‖ := by
    let l := fun i : ℕ => i+j+1
    have inj : Function.Injective l := by intro x y h; unfold l at h; omega
    have cmp (i) : b j i ≤ c (l i) * ‖f j‖ := by
      unfold b c l
      rw [norm_mul,Complex.norm_conj,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw (by omega)) (norm_nonneg _)) (norm_nonneg _)
    have cs : Summable (fun i => c i * ‖f j‖) := ha.mul_right _
    have bs : Summable (b j) := Summable.of_nonneg_of_le (bp j) cmp (cs.comp_injective inj)
    refine ⟨bs,?_⟩
    rw [←tsum_mul_right]
    exact bs.tsum_le_tsum_of_inj l inj (fun i _ => mul_nonneg (cp i) (norm_nonneg _)) cmp cs
  obtain ⟨row,rows,le⟩ := exchange b bp (fun j => ‖f j‖) hf (∑' i, c i) col
  have ab (i) : Summable (fun j => ‖a (i+j+1)*conj (f j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => le_mul_of_one_le_left (norm_nonneg _) (one i)) (row i)
  have cmp (i) : w i * ‖down a f i‖ ≤ ∑' j, b j i := by
    unfold b
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (ab i)) (wp i)
  have ds : Summable (fun i => w i * ‖down a f i‖) := Summable.of_nonneg_of_le (fun i => mul_nonneg (wp i) (norm_nonneg _)) cmp rows
  exact ⟨ab,ds,(ds.tsum_le_tsum cmp rows).trans le⟩
end Collision
