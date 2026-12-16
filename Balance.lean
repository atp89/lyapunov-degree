module

public import Exponent
public import GeomTail

@[expose] public section

open Finset Real
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]

def raw (p : ℕ) (A d : ℝ) : ℝ := 1 / (A^p*d^2)
def splitWeight (p : ℕ) (A d : ι → ℝ) (i : ι) :=
  raw p (A i) (d i) / ∑ k, raw p (A k) (d k)

theorem weight_le (p : ℕ) {A d : ι → ℝ} (pa : ∀ i, 0 < A i) (pd : ∀ i, 0 < d i)
    (i j : ι) :
    splitWeight p A d i * (A i)^p * (d i)^2 ≤ (A j)^p * (d j)^2 := by
  let Z := ∑ k, raw p (A k) (d k)
  have pr (k) : 0 < raw p (A k) (d k) := by
    have := pa k
    have := pd k
    unfold raw
    positivity
  have hj : raw p (A j) (d j) ≤ Z := single_le_sum (f:=fun k => raw p (A k) (d k))
    (fun k _ => (pr k).le) (mem_univ j)
  apply le_trans (b:=raw p (A i) (d i) / raw p (A j) (d j) * A i^p * d i^2)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pr i).le (pr j) hj) (pow_nonneg (pa i).le _)) (sq_nonneg _)
  · have := pa i
    have := pd i
    have := pa j
    have := pd j
    unfold raw
    exact le_of_eq (by field_simp)

theorem weight_pos (p : ℕ) {A d : ι → ℝ} (pa : ∀ i, 0 < A i) (pd : ∀ i, 0 < d i)
    (i : ι) : 0 < splitWeight p A d i := by
  have pr (k) : 0 < raw p (A k) (d k) := by
    have := pa k
    have := pd k
    unfold raw
    positivity
  have : Nonempty ι := ⟨i⟩
  exact div_pos (pr i) (sum_pos (fun k _ => pr k) univ_nonempty)

theorem balanced_cost (p : ℕ) {A d : ι → ℝ} (pa : ∀ i, 0 < A i) (pd : ∀ i, 0 < d i)
    (i j : ι) {r : ℝ} (rd : r ≤ d i) (near : d j ≤ d i) :
    splitWeight p A d i * (1+r/d j) * (A i)^p ≤ 2*(A j)^p := by
  have t := pd j
  have u := pd i
  have ad : (1+r/d j)*d j^2 ≤ 2*d i^2 := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right rd t.le,mul_le_mul_of_nonneg_left near u.le,
      sq_le_sq₀ t.le u.le |>.mpr near]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos t)
  have g := mul_le_mul_of_nonneg_left ad
    (mul_nonneg (weight_pos p pa pd i).le (pow_nonneg (pa i).le p))
  linarith only [g,weight_le p pa pd i j]

/-- At the nearest site, only triangle inequalities and b_k ≤ r_k
are needed for the product comparison. -/
theorem nearest_product {d r b : ι → ℝ} {a : ι → ι → ℝ} {j : ι}
    (pr : ∀ k, 0 < r k) (br : ∀ k, b k ≤ r k)
    (bn : ∀ k, 0 ≤ b k) (nn : ∀ k, 0 ≤ a j k)
    (tri : ∀ k, a j k ≤ (d j-r j)+(d k-r k)) (near : ∀ k, d j ≤ d k) :
    (∏ k, (r j+a j k+b k)^2) ≤ 4^Fintype.card ι * ∏ k, d k^2 := by
  have h (k) : (r j+a j k+b k)^2 ≤ 4*d k^2 := by
    rw [show (4:ℝ)*d k^2 = (2*d k)^2 by ring]
    exact pow_le_pow_left₀ (by linarith [pr j,nn k,bn k]) (by linarith [tri k,br k,near k]) _
  have g := prod_le_prod₀ (s:=univ) (fun k _ => sq_nonneg _) (fun k _ => h k)
  simpa only [prod_mul_distrib,prod_const,card_univ] using g
end Balanced
