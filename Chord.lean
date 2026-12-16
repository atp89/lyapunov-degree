module

public import ComplexSplit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Real
noncomputable section
namespace Balanced
def L : ℝ := 2+π^2
def chord (r x : ℝ) := r^2+2*(1-cos x)
def displaced (r x h : ℝ) : ℂ :=
  (r:ℂ)^2+2*(1-Complex.cos ((x:ℂ)+(h:ℂ)*Complex.I))

theorem chord_bounds {r x : ℝ} (pr : 0 < r) (hx : |x| ≤ π) :
    0 < chord r x ∧ chord r x ≤ (r+|x|)^2 ∧ (r+|x|)^2 ≤ L * chord r x := by
  have a := cos_le_one_sub_mul_cos_sq hx
  have b : 2*x^2 ≤ π^2*(1-cos x) := by
    have e : 2/π^2*x^2 ≤ 1-cos x := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
    linarith
  unfold chord L
  have h := cos_le_one x
  refine ⟨by nlinarith,?_,?_⟩
  · nlinarith [one_sub_sq_div_two_le_cos (x:=x),sq_abs x,mul_nonneg pr.le (abs_nonneg x)]
  · nlinarith [sq_abs x,sq_nonneg (r-|x|),mul_nonneg (sq_nonneg π) (sq_nonneg r),
      mul_nonneg (sq_nonneg π) (sub_nonneg.mpr h)]

private theorem hyp {h : ℝ} (hh : |h| ≤ 1) :
    |cosh h-1| ≤ h^2 ∧ |sinh h| ≤ 2*|h| := by
  have p := Real.norm_exp_sub_one_sub_id_le (x:=h) (by rwa [Real.norm_eq_abs])
  have n := Real.norm_exp_sub_one_sub_id_le (x:=-h) (by rwa [Real.norm_eq_abs,abs_neg])
  simp only [Real.norm_eq_abs,abs_neg,sq_abs,abs_le] at p n
  rw [cosh_eq,sinh_eq,abs_le,abs_le]
  have u : h^2 ≤ |h| := by nlinarith [sq_abs h,abs_nonneg h]
  constructor <;> constructor <;> linarith [le_abs_self h,neg_le_abs h]

theorem chord_change {r x h ε : ℝ} (pr : 0 < r)
    (small : |h| ≤ 1) (se : ε ≤ 1) (le : |h| ≤ ε*(r+|x|)) :
    ‖displaced r x h - (chord r x:ℂ)‖ ≤ 6*ε*(r+|x|)^2 := by
  obtain ⟨a,b⟩ := hyp small
  have e : displaced r x h - (chord r x:ℂ) =
      ((-2*cos x*(cosh h-1):ℝ):ℂ) + ((2*sin x*sinh h:ℝ):ℂ) * Complex.I := by
    unfold displaced chord
    rw [Complex.cos_add,Complex.cos_mul_I,Complex.sin_mul_I]
    push_cast
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have cp := mul_le_mul (abs_cos_le_one x) a (abs_nonneg _) zero_le_one
  have sp := mul_le_mul (abs_sin_le_abs (x:=x)) b (abs_nonneg _) (abs_nonneg x)
  have pd : 0 < r+|x| := by positivity
  have hu : |h| ≤ r+|x| := le.trans (mul_le_of_le_one_left pd.le se)
  have g : h^2 ≤ ε*(r+|x|)^2 := by
    nlinarith [mul_le_mul hu le (abs_nonneg _) pd.le,sq_abs h]
  have u : |x| * |h| ≤ ε*(r+|x|)^2 := by
    linarith only [mul_le_mul (show |x| ≤ r+|x| by linarith) le (abs_nonneg _) pd.le]
  linarith only [cp,sp,g,u]
end Balanced
