module

public import RelativeMotion

@[expose] public section

open Finset Real OneWindow Collision
noncomputable section
namespace Soft
variable {m : ℕ} (a r : Fin m → ℝ) {z w : ℂ} {t : ℝ}
def piece (z : ℂ) (i : Fin m) :=
  (r i:ℂ)*∏ j ∈ univ.erase i, den a r j z*twin a r j z
theorem alignedSum (pr : ∀ i, 0 < r i) (unit : ‖z‖=1) :
    ‖∑ i,piece a r z i‖ = ∑ i,‖piece a r z i‖ := by
  let c := fun i => r i * ∏ j ∈ univ.erase i, rad a r z j
  have pos (i) : 0 ≤ c i := mul_nonneg (pr i).le (prod_nonneg fun j _ => sq_nonneg _)
  have he (i) : piece a r z i = z^(m-1)*(c i:ℂ) := by
    unfold piece
    simp_rw [boundary a r z unit]
    rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      ←Complex.ofReal_prod]
    unfold c rad;rw [Complex.ofReal_mul];ring
  simp_rw [he]
  rw [←mul_sum,←Complex.ofReal_sum,norm_mul,norm_pow,unit,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun i _ => pos i)]
  apply sum_congr rfl;intro i _
  rw [norm_mul,norm_pow,unit,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i)]
def short (m : ℕ) (t : ℝ) := (1+t)^(4*m) ≤ 1+1/8
theorem stableFraction (pr : ∀ i, 0 < r i) (unit : ‖z‖=1)
    (pt : 0 ≤ t) (st : short m t)
    (h : ∀ i, Rel t (den a r i w) (den a r i z))
    (ht : ∀ i, Rel t (twin a r i w) (twin a r i z)) (u : ℝ) :
    (∏ i, den a r i w)^4 ≠ 0 ∧
    ‖rational a r u w - rational a r u z‖ ≤ ‖rational a r u z‖/2 := by
  have pp : 1 ≤ 1+t := by linarith
  have le (k : ℕ) (hk : k ≤ 4*m) : (1+t)^k-1 ≤ 1/8 := by
    have := (pow_le_pow_right₀ pp hk).trans st;linarith
  have d : Rel (1/8) ((∏ i, den a r i w)^4) ((∏ i, den a r i z)^4) := by
    have p := Rel.prod _ _ pt h univ
    rw [card_univ,Fintype.card_fin] at p
    have p4 := p.fourth (sub_nonneg.mpr (one_le_pow₀ pp))
    rw [show 1+((1+t)^m-1)=(1+t)^m by ring,←pow_mul] at p4
    exact p4.grow (le _ (by omega))
  have dn : (∏ i, den a r i z)^4 ≠ 0 :=
    pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ => norm_pos_iff.mp (denom_pos a r pr i z unit.le)))
  have pn (i) : Rel (1/8) (piece a r w i) (piece a r z i) := by
    apply Rel.left
    have q := Rel.prod _ _ (show 0 ≤ (1+t)*(1+t)-1 by nlinarith)
      (fun j => (h j).mul (ht j) pt) (univ.erase i)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      show 1+((1+t)*(1+t)-1)=(1+t)^2 by ring,←pow_mul] at q
    exact q.grow (le _ (by omega))
  have pn' : Rel (1/8) (numerator a r w) (numerator a r z) := Rel.addAll _ _ pn (alignedSum a r pr unit)
  exact ⟨d.nz dn,(pn'.left (u:ℂ)).quotient d dn⟩
end Soft
