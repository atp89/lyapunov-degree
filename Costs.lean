module

public import Intrinsic

@[expose] public section

open Real Collision
noncomputable section
namespace Ordered
variable {m : ℕ}
theorem cost_lower (i : Fin m) (b s : Fin m → ℝ) (a : Fin m → Fin m → ℝ)
    (bn : ∀ j, 0 ≤ b j) (bo : ∀ j, b j ≤ 1) (sn : ∀ j, 0 ≤ s j) (sp : ∀ j, s j ≤ π)
    (an : ∀ j k, 0 ≤ a j k) (tri : ∀ j, a i j ≤ s i+s j)
    (near : ∀ j, b i+s i ≤ b j+s j) {p A M e w ρ : ℝ} (pa : 0 < p) (ha : p ≤ A)
    (pe : 0 < e) (se : e ≤ 1) (cap : e*(1+π) ≤ 1)
    (tiny : (M*13^m+M)*e*J^m ≤ p/2) (wn : 0 ≤ w)
    (hit : w = 1 ∨ ∃ (y : Fin m → ℝ) (B : ℝ), (∀ j, 0 ≤ y j) ∧
      (∀ j, |y j-s j| ≤ w) ∧ 0 < B ∧ B ≤ M ∧ (w ≤ e*(1+π) → B-A ≤ M*e) ∧
      2*(A*raw b s) ≤ B*raw b y)
    (least : ρ ≤ mass (b i) (fun j => a i j+b j)) :
    p*e*ρ ≤ (4^m*J^m)*(w*(A*raw b s)) := by
  obtain ⟨nn,_,lo⟩ := raw_bounds bn bo sn sp
  have sm : e*(b i+s i) ≤ e*(1+π) :=
    mul_le_mul_of_nonneg_left (add_le_add (bo i) (sp i)) pe.le
  have floor : e*(b i+s i)*raw b s ≤ w*raw b s := by
    rcases hit with h|⟨y,B,yn,cl,pb,hb,ab,dup⟩
    · exact mul_le_mul_of_nonneg_right ((sm.trans cap).trans_eq h.symm) nn
    by_cases v : w ≤ e*(b i+s i)
    · have eq := no_double bn bo sn sp yn pe se (fun j =>
        (cl j).trans (v.trans (mul_le_mul_of_nonneg_left (near j) pe.le))) pa ha pb hb
        (ab (v.trans sm)) tiny dup
      rw [eq,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (le_of_not_ge v) nn
  have cmp := least.trans (proxy i b s a bn sn an tri near)
  have pj := jp
  have t := cmp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left lo (add_nonneg (bn i) (sn i))) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos pa pe).le,
    mul_le_mul_of_nonneg_left floor (show 0 ≤ 4^m*J^m*p by positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ 4^m*J^m*w*raw b s by positivity)]

theorem cost_upper (P : Samples m) {p B U σ : ℝ} (pa : 0 < p)
    (big : ((2*B)/p)*((P.c^2)^m*J^m) < (P.L/2)^2)
    (origin : U ≤ B*volume P.u)
    (test : ∀ k, 2*U ≤ p*P.raw k → σ ≤ (2*P.L*P.R)*U) :
    σ ≤ (2*P.L*B)*(P.R*volume P.u) := by
  obtain ⟨k,h⟩ := P.boost big
  rw [div_mul_eq_mul_div,div_lt_iff₀ pa] at h
  have t := test k (by linarith only [h,origin])
  have r : 0 < P.R := by linarith [P.short,P.pu P.i]
  have l := P.pL
  have pl : 0 < P.L := by linarith
  linarith only [t,mul_le_mul_of_nonneg_left origin (show 0 ≤ 2*P.L*P.R by positivity)]
end Ordered
