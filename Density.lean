module

public import Balance

@[expose] public section

open Finset Real
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]
def density (r d : ι → ℝ) := ∑ k, r k / d k^2

theorem density_control {r d : ι → ℝ} (pr : ∀ i, 0 < r i) (pd : ∀ i, 0 < d i)
    {j : ι} {Y : ℝ} (h : d j ≤ Y*r j) :
    1 / d j ≤ Y * density r d := by
  have p := pd j
  have py : 0 < Y := pos_of_mul_pos_left (p.trans_le h) (pr j).le
  have le : r j/d j^2 ≤ density r d :=
    single_le_sum (f:=fun i => r i/d i^2)
      (fun i _ => div_nonneg (pr i).le (sq_nonneg _)) (mem_univ j)
  apply le_trans _ (mul_le_mul_of_nonneg_left le py.le)
  field_simp
  exact h

theorem absorb_power {x c : ℝ} (p : ℕ) (hx : 0 ≤ x) (hc : 0 < c) :
    x^(p+1) ≤ (((p:ℝ)+1)/c)^(p+1)*exp (c*x) := by
  let k := p+1
  have pp : (0:ℝ) < k := by unfold k; positivity
  have eq : ((k:ℝ)/c)*(c*x/k) = x := by field_simp
  have le : x ≤ ((k:ℝ)/c)*exp (c*x/k) := by
    conv_lhs => rw [←eq]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (c*x/k)]) (by positivity)
  have q := pow_le_pow_left₀ hx le k
  rw [mul_pow,←exp_nat_mul,show (k:ℝ)*(c*x/k) = c*x by field_simp] at q
  simpa only [k,Nat.cast_add,Nat.cast_one] using q

def constant (p : ℕ) (c T : ℝ) :=
  2 * (((p:ℝ)+1)/c)^(p+1) * exp (-(c*T))

/-- The extra power used for integrability no longer comes from
the angular cutoff. It is supplied by one factor Y in the exponential. -/
theorem pointwise (p : ℕ) {c T Y : ℝ} (hc : 0 < c) (ht : 1 ≤ T)
    {A r d : ι → ℝ} (pr : ∀ i, 0 < r i) (dr : ∀ i, r i ≤ d i)
    (pa : ∀ i, 0 < A i) (i j : ι) (near : ∀ k, d j ≤ d k)
    (localBound : A j ≤ Y) (floor : T*d j ≤ A j*r j) :
    splitWeight p A d i * (1+r i/d j) * A i^p * exp (-(2*c*Y)) / d j ≤
      constant p c T * density r d := by
  have pd (k) := (pr k).trans_le (dr k)
  have py := (pa j).trans_le localBound
  have dh := pd j
  have bound : T ≤ A j := by
    apply le_of_mul_le_mul_right _ dh
    exact floor.trans (mul_le_mul_of_nonneg_left (dr j) (pa j).le)
  have dd : d j ≤ Y*r j := (le_mul_of_one_le_left dh.le ht).trans
    (floor.trans (mul_le_mul_of_nonneg_right localBound (pr j).le))
  have dm : 0 ≤ density r d := sum_nonneg (fun k _ => div_nonneg (pr k).le (sq_nonneg _))
  have a := (balanced_cost p pa pd i j (dr i) (near i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pa j).le localBound p) (by norm_num))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a
    (exp_pos (-(2*c*Y))).le) dh.le).trans
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_left (density_control pr pd dd) (by positivity :
    0 ≤ 2*Y^p*exp (-(2*c*Y)))).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dm
  calc
    _ = 2*Y^(p+1)*exp (-(2*c*Y)) := by rw [pow_succ];ring
    _ ≤ 2*((((p:ℝ)+1)/c)^(p+1)*exp (c*Y))*exp (-(2*c*Y)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb_power p py.le hc)
        (by norm_num)) (exp_pos _).le
    _ ≤ constant p c T := by
      unfold constant
      rw [←mul_assoc,mul_assoc _ (exp (c*Y)),←exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      nlinarith [bound.trans localBound]
end Balanced
