module

public import Shift

@[expose] public section

open Finset
noncomputable section
namespace Collision
def mass {m : ℕ} (a : ℝ) (u : Fin m → ℝ) := a * ∏ j, (a+u j)^2

/-- Two local mass equations at the same t force the radius comparison.
The offsets at the two sites differ by at most d by the triangle inequality. -/
theorem mass_ratio {m : ℕ} (a b d : ℝ) (u v : Fin m → ℝ)
    (pa : 0 < a) (ab : a ≤ b) (dd : 0 ≤ d)
    (nn : ∀ j, 0 ≤ u j ∧ 0 ≤ v j)
    (sep : ∀ j, u j ≤ v j + d)
    (eq : mass a u = mass b v) :
    b/a ≤ (1+d/b)^(2*m) := by
  have pb := pa.trans_le ab
  let C := 1+d/b
  have cp : 0 < C := by unfold C; positivity
  have bound (j : Fin m) : (a+u j)^2 ≤ (C*(b+v j))^2 := by
    have := nn j
    apply pow_le_pow_left₀ (by linarith)
    have le : 0 ≤ d/b*v j := mul_nonneg (by positivity) this.2
    have q : d/b*b=d := div_mul_cancel₀ _ pb.ne'
    unfold C
    linarith [sep j]
  have z : (∏ j, (a+u j)^2) ≤ ∏ j, (C*(b+v j))^2 :=
    prod_le_prod₀ (by intros; positivity) (fun j _ => bound j)
  simp_rw [mul_pow] at z
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul] at z
  have pos : 0 < ∏ j, (b+v j)^2 := prod_pos (fun j _ => by have := (nn j).2; positivity)
  rw [div_le_iff₀ pa]
  apply le_of_mul_le_mul_right _ pos
  unfold mass at eq
  rw [←eq]
  change _ ≤ C^(2*m)*a*_
  exact (mul_le_mul_of_nonneg_left z pa.le).trans_eq (by ring)

/-- A finite family of pairs with arbitrary overlap. The trial cap is independent
of both the common mass and the separation between sites. -/
theorem shift_from_mass {m N : ℕ} (M : ℝ) (hm : 1 ≤ M)
    (a b d : Fin N → ℝ) (u v : Fin N → Fin m → ℝ)
    (pa : ∀ i, 0 < a i) (ab : ∀ i, a i ≤ b i) (dd : ∀ i, 0 ≤ d i)
    (nn : ∀ i j, 0 ≤ u i j ∧ 0 ≤ v i j)
    (sep : ∀ i j, u i j ≤ v i j + d i)
    (eq : ∀ i, mass (a i) (u i) = mass (b i) (v i)) :
    ∃ L, 16 ≤ L ∧ L ≤ trials M (2*m) N ∧
      ∀ i, d i ≤ L*a i/8 ∨ M*L*b i < d i :=
  common_shift M hm _ _ a b d pa ab dd
    (fun i => mass_ratio _ _ _ _ _ (pa i) (ab i) (dd i) (nn i) (sep i) (eq i))
end Collision
