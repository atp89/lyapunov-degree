module

public import ComplexFloor

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered.Frame
variable {m : ℕ} (f : Frame m) {q g e u l a A M : ℝ}
theorem complex_positive (x : Fin m → ℝ) (sx : ∀ i, f.s i = |x i|)
    (c : f.Cut q g) (pa : 0 < a) (ha : a ≤ A) (pl : 0 < l)
    (budget : l*(m*(C*4^m)) ≤ a/(2*(9*J)^m))
    (pe : 0 < e) (se : 2*e ≤ 1) (tiny : 24*e*L ≤ 1)
    (hu : |u| ≤ 1) (small : ∀ i, |u| ≤ e*f.d i)
    (Z : ℂ) (pz : ‖Z‖ ≤ M) (pm : 0 ≤ M) (az : ‖Z-(A:ℂ)‖ ≤ M*e)
    (room : loss m M l * e ≤ floorK m a q l/2) :
    floorK m a q l/2 * f.S ≤ (f.complexU x Z q l u).re := by
  have real := f.real_positive c pa ha pl budget
  have move : ‖f.complexU x Z q l u - (f.realU A q l:ℂ)‖ ≤ loss m M l * e*f.S := by
    unfold complexU realU
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      add_sub_add_comm,←mul_sub,←mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos f.pt]
    unfold loss
    linarith only [f.baseZ x sx pe (by linarith) hu small Z pz pm az,
      mul_le_mul_of_nonneg_left (f.corrZ c pe se tiny hu small) pl.le]
  have z := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans move)
  rw [Complex.sub_re,Complex.ofReal_re] at z
  linarith only [real,z,mul_le_mul_of_nonneg_right room f.spos.le]

theorem width {m : ℕ} (pa : 0 < a) (pq : 0 < q) (pl : 0 < l) (pm : 0 ≤ M) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      2*e ≤ 1 ∧ 24*e*L ≤ 1 ∧ loss m M l*e ≤ floorK m a q l/2 := by
  have p := floorK_pos (m:=m) pa pq pl
  have lp : 0 < L := by unfold L;positivity
  have S : 0 < 1+loss m M l := by have := qp;unfold loss;positivity
  refine ⟨min (1/2) (min (1/(24*L)) (floorK m a q l/2/(1+loss m M l))),by positivity,?_⟩
  intro e pe h
  simp only [le_min_iff] at h
  exact ⟨by linarith [h.1],by linarith [(le_div_iff₀ (by positivity : 0 < 24*L)).mp h.2.1],
    by linarith [(le_div_iff₀ S).mp h.2.2]⟩

theorem speed {n D k e : ℝ} {U : ℂ} (pn : 0 < n) (pd : 0 < D) (pe : 0 < e)
    (floor : k/2 * f.S ≤ U.re) :
    2*(e*k/(4*4^m))*(n*D*(4^m*f.S)) ≤ ((n:ℂ)*U).re*(e*D) := by
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have l := mul_le_mul_of_nonneg_right floor (show 0 ≤ n*e*D by positivity)
  have eq : 2*(e*k/(4*4^m))*(n*D*(4^m*f.S)) = k/2*f.S*(n*e*D) := by field_simp;ring
  linarith only [eq,l]
end Ordered.Frame
