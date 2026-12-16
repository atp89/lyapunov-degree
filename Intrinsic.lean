module

public import Link
public import ComplexFloor

@[expose] public section

open Finset Real Collision
noncomputable section
namespace Ordered
theorem bdiff {b s y e : ℝ} (bn : 0 ≤ b) (bo : b ≤ 1) (sn : 0 ≤ s)
    (yn : 0 ≤ y) (se : e ≤ 1) (close : |y-s| ≤ e*(b+s)) :
    |base b y - base b s| ≤ 6*e*(b+s)^2 := by
  have u : |sin ((s+y)/2)| ≤ 2*(b+s) := by
    apply abs_sin_le_abs.trans
    have := close.trans (mul_le_of_le_one_left (add_nonneg bn sn) se)
    rw [abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp this).2]
  have v : |sin ((s-y)/2)| ≤ e*(b+s)/2 := by
    apply abs_sin_le_abs.trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm]
    linarith
  have h : |cos s - cos y| ≤ 2*e*(b+s)^2 := by
    rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul u v (abs_nonneg _) (by positivity)]
  have w : base b y - base b s = 2*(1-b)*(cos s-cos y) := by unfold base;ring
  rw [w,abs_mul,abs_of_nonneg (by nlinarith : 0 ≤ 2*(1-b))]
  nlinarith only [h,abs_nonneg (cos s-cos y),mul_nonneg bn (abs_nonneg (cos s-cos y))]
variable {m : ℕ}
def raw (b s : Fin m → ℝ) := ∏ i, base (b i) (s i)
theorem raw_bounds {b s : Fin m → ℝ} (bn : ∀ i, 0 ≤ b i) (bo : ∀ i, b i ≤ 1)
    (sn : ∀ i, 0 ≤ s i) (sp : ∀ i, s i ≤ π) :
    0 ≤ raw b s ∧ raw b s ≤ volume (fun j => b j+s j) ∧
    volume (fun j => b j+s j) ≤ J^m*raw b s := by
  have u (i) : 0 ≤ base (b i) (s i) := by unfold base;nlinarith [bo i,cos_le_one (s i)]
  exact ⟨prod_nonneg fun i _ => u i,prod_le_prod₀ (fun i _ => u i)
    (fun i _ => (base_bounds (bn i) (bo i) (sn i) (sp i)).2),base_product b s bn bo sn sp⟩
theorem no_double {b s y : Fin m → ℝ} {a A B M e : ℝ}
    (bn : ∀ i, 0 ≤ b i) (bo : ∀ i, b i ≤ 1)
    (sn : ∀ i, 0 ≤ s i) (sp : ∀ i, s i ≤ π) (yn : ∀ i, 0 ≤ y i)
    (pe : 0 < e) (se : e ≤ 1) (close : ∀ i, |y i-s i| ≤ e*(b i+s i))
    (pa : 0 < a) (ha : a ≤ A) (pb : 0 < B) (hB : B ≤ M) (ab : B-A ≤ M*e)
    (tiny : (M*13^m+M)*e*J^m ≤ a/2) (double : 2*(A*raw b s) ≤ B*raw b y) :
    raw b s = 0 := by
  have v := prod_motion (fun i => (base (b i) (s i):ℂ)) (fun i => (base (b i) (y i):ℂ))
    (fun i => b i+s i) pe se
    (by
      intro i
      have u : 0 ≤ base (b i) (s i) := by unfold base;nlinarith [bo i,cos_le_one (s i)]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u]
      exact (base_bounds (bn i) (bo i) (sn i) (sp i)).2)
    (by
      intro i
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact bdiff (bn i) (bo i) (sn i) (yn i) se (close i)) univ
  rw [←Complex.ofReal_prod,←Complex.ofReal_prod,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    card_univ,Fintype.card_fin] at v
  obtain ⟨nn,up,lo⟩ := raw_bounds bn bo sn sp
  have step : raw b y - raw b s ≤ 13^m*e*(J^m*raw b s) :=
    (le_abs_self _).trans (v.trans (mul_le_mul_of_nonneg_left lo (by positivity)))
  have pj := jp
  have yb : B*raw b y - A*raw b s ≤ (M*13^m+M)*e*J^m*raw b s := by
    have u := mul_le_mul_of_nonneg_left step pb.le
    have w := mul_le_mul_of_nonneg_right hB (show 0 ≤ 13^m*e*(J^m*raw b s) by positivity)
    have pm := pb.trans_le hB
    linarith only [u,w,mul_le_mul_of_nonneg_right ab nn,mul_le_mul_of_nonneg_left (up.trans lo)
      (mul_pos pm pe).le]
  by_contra h
  have p := lt_of_le_of_ne nn (Ne.symm h)
  linarith only [yb,mul_le_mul_of_nonneg_right tiny nn,double,
    mul_le_mul_of_nonneg_right ha nn,mul_pos pa p]
end Ordered
