module

public import SplitBridge

@[expose] public section

open Finset Real
noncomputable section
namespace Soft
def Rel (t : ℝ) (x y : ℂ) := ‖x-y‖ ≤ t*‖y‖
namespace Rel
variable {s t : ℝ} {a b c d : ℂ}
theorem iff : Rel t a b ↔ ‖a-b‖ ≤ t*‖b‖ := by simp [Rel]
theorem grow (h : Rel s a b) (le : s ≤ t) : Rel t a b :=
  iff.mpr ((iff.mp h).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)))
theorem mul (h : Rel s a b) (g : Rel t c d) (_pt : 0 ≤ t) :
    Rel ((1+s)*(1+t)-1) (a*c) (b*d) := by
  have ha : ‖a‖ ≤ (1+s)*‖b‖ := by linarith only [norm_sub_norm_le a b,iff.mp h]
  apply iff.mpr
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  have x := mul_le_mul ha (iff.mp g) (norm_nonneg _) ((norm_nonneg _).trans ha)
  linarith only [x,mul_le_mul_of_nonneg_right (iff.mp h) (norm_nonneg d)]
theorem left (h : Rel s a b) (z : ℂ) : Rel s (z*a) (z*b) := by
  apply iff.mpr; rw [←mul_sub,norm_mul,norm_mul,mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (iff.mp h) (norm_nonneg _)
theorem prod {ι : Type} (f g : ι → ℂ) (p : 0 ≤ t) (h : ∀ i, Rel t (f i) (g i))
    (S : Finset ι) : Rel ((1+t)^S.card-1) (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Rel]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ',mul_comm (f i),mul_comm (g i),mul_comm (1+t)]
    have r := ih.mul (h i) p
    rwa [show 1+((1+t)^S.card-1)=(1+t)^S.card by ring] at r
theorem fourth (h : Rel t a b) (p : 0 ≤ t) : Rel ((1+t)^4-1) (a^4) (b^4) := by
  simpa using prod (fun _ : Fin 4 => a) (fun _ => b) p (fun _ => h) univ
theorem addAll {ι : Type} [Fintype ι] (f g : ι → ℂ) (h : ∀ i, Rel t (f i) (g i))
    (eq : ‖∑ i,g i‖=∑ i, ‖g i‖) : Rel t (∑ i,f i) (∑ i,g i) := by
  apply iff.mpr
  rw [←sum_sub_distrib,eq,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun i _ => iff.mp (h i)))
theorem nz (h : Rel (1/8) c d) (pd : d ≠ 0) : c ≠ 0 := by
  have u := iff.mp h
  intro z;rw [z,zero_sub,norm_neg] at u;linarith [norm_pos_iff.mpr pd]
theorem quotient (h : Rel (1/8) a b) (g : Rel (1/8) c d) (pd : d ≠ 0) :
    ‖a/c-b/d‖ ≤ ‖b/d‖/2 := by
  have pc := g.nz pd
  have low : (7/8)*‖d‖ ≤ ‖c‖ := by linarith [iff.mp g,norm_sub_norm_le d c,norm_sub_rev d c]
  rw [div_sub_div _ _ pc pd,norm_div,norm_div,norm_mul,div_le_iff₀ (mul_pos (norm_pos_iff.mpr pc) (norm_pos_iff.mpr pd))]
  rw [show a*d-c*b=(a-b)*d+(d-c)*b by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_sub_rev d c]
  have eq : ‖b‖/‖d‖/2*(‖c‖*‖d‖) = ‖b‖*‖c‖/2 := by have := norm_pos_iff.mpr pd;field_simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right (iff.mp h) (norm_nonneg d),
    mul_le_mul_of_nonneg_right (iff.mp g) (norm_nonneg b),
    mul_le_mul_of_nonneg_left low (norm_nonneg b),mul_nonneg (norm_nonneg b) (norm_nonneg d)]
end Rel
end Soft
