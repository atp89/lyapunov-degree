module

public import Scales

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered
private theorem hyp {h : ℝ} (hh : |h| ≤ 1) :
    |cosh h-1| ≤ h^2 ∧ |sinh h| ≤ 2*|h| := by
  have p := Real.norm_exp_sub_one_sub_id_le (x:=h) (by rwa [Real.norm_eq_abs])
  have n := Real.norm_exp_sub_one_sub_id_le (x:=-h) (by rwa [Real.norm_eq_abs,abs_neg])
  simp only [Real.norm_eq_abs,abs_neg,sq_abs,abs_le] at p n
  rw [cosh_eq,sinh_eq,abs_le,abs_le]
  have u : h^2 ≤ |h| := by nlinarith [sq_abs h,abs_nonneg h]
  constructor <;> constructor <;> linarith [le_abs_self h,neg_le_abs h]

def zK (r y u : ℝ) :=
  Complex.sin ((y:ℂ)+(u:ℂ)*Complex.I) / displaced r y u
def zB (b x u : ℝ) : ℂ :=
  (b:ℂ)^2 + 2*(1-b)*(1-Complex.cos ((x:ℂ)+(u:ℂ)*Complex.I))
def Q := 4*L*(6+12*L)
theorem qp : 0 < Q := by unfold Q L;positivity
theorem sin_motion {y u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.sin ((y:ℂ)+(u:ℂ)*Complex.I) - (sin y:ℂ)‖ ≤ 3*|u| := by
  obtain ⟨a,b⟩ := hyp hu
  have e : Complex.sin ((y:ℂ)+(u:ℂ)*Complex.I) - (sin y:ℂ) =
      ((sin y*(cosh u-1):ℝ):ℂ) + ((cos y*sinh u:ℝ):ℂ)*Complex.I := by
    rw [Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I]
    push_cast;ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul]
  nlinarith [mul_le_mul (abs_sin_le_one y) a (abs_nonneg _) zero_le_one,
    mul_le_mul (abs_cos_le_one y) b (abs_nonneg _) zero_le_one,sq_abs u,abs_nonneg u]
theorem kmotion {r y u e d : ℝ} (pr : 0 < r) (hy : |y| ≤ π) (hu : |u| ≤ 1)
    (he : 0 < e) (se : 2*e ≤ 1) (tiny : 24*e*L ≤ 1)
    (small : |u| ≤ e*d) (bd : d ≤ 2*(r+|y|)) :
    displaced r y u ≠ 0 ∧ d*‖zK r y u - (K r y:ℂ)‖ ≤ Q*e := by
  let v := r+|y|
  have pv : 0 < v := by unfold v;positivity
  have pl : 0 < L := by unfold L;positivity
  have w : |u| ≤ 2*e*v := by unfold v;nlinarith [mul_le_mul_of_nonneg_left bd he.le]
  have z : ‖displaced r y u - (chord r y:ℂ)‖ ≤ 12*e*v^2 := by
    linarith only [chord_change pr hu se w]
  obtain ⟨p,_,l⟩ := chord_bounds pr hy
  have low : v^2 ≤ 2*L*‖displaced r y u‖ := by
    have a := norm_sub_norm_le (chord r y:ℂ) (displaced r y u)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at a
    change v^2 ≤ L*_ at l
    linarith only [l,mul_le_mul_of_nonneg_left (a.trans z) pl.le,
      mul_le_mul_of_nonneg_right tiny (sq_nonneg v)]
  have nz : displaced r y u ≠ 0 := by
    intro e0;rw [e0,norm_zero,mul_zero] at low;exact not_lt_of_ge low (by positivity)
  have k : v*|K r y| ≤ L := by
    rw [K,abs_div,abs_of_pos p,←mul_div_assoc,div_le_iff₀ p]
    exact (mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans
      (le_add_of_nonneg_left pr.le)) pv.le).trans (by simpa [v,pow_two] using l)
  have equ : (zK r y u - (K r y:ℂ))*displaced r y u =
      (Complex.sin ((y:ℂ)+(u:ℂ)*Complex.I)-(sin y:ℂ)) -
      (K r y:ℂ)*(displaced r y u-(chord r y:ℂ)) := by
    have j : (K r y:ℂ)*(chord r y:ℂ) = (sin y:ℂ) := by
      exact_mod_cast (div_mul_cancel₀ (sin y) p.ne')
    unfold zK
    rw [sub_mul,div_mul_cancel₀ _ nz,mul_sub,j];ring
  have u1 : ‖zK r y u - (K r y:ℂ)‖*‖displaced r y u‖ ≤ (6+12*L)*e*v := by
    rw [←norm_mul,equ]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [sin_motion (y:=y) hu,w,mul_le_mul_of_nonneg_left z (abs_nonneg (K r y)),
      mul_le_mul_of_nonneg_right k (show 0 ≤ 12*e*v by positivity)]
  refine ⟨nz,?_⟩
  apply le_of_mul_le_mul_right _ pv
  unfold Q
  change d ≤ 2*v at bd
  let N := ‖zK r y u - (K r y:ℂ)‖
  change d*N*v ≤ _
  have hn : 0 ≤ N := norm_nonneg _
  linarith only [mul_le_mul_of_nonneg_right bd (mul_nonneg hn pv.le),
    mul_le_mul_of_nonneg_left low hn,mul_le_mul_of_nonneg_left u1 pl.le]
theorem bmotion {b x u e r : ℝ} (pr : 0 < r) (bn : 0 ≤ b) (bo : b ≤ 1)
    (hu : |u| ≤ 1) (se : e ≤ 1) (small : |u| ≤ e*(r+|x|)) :
    ‖zB b x u - (base b |x|:ℂ)‖ ≤ 6*e*(r+|x|)^2 := by
  have id : zB b x u - (base b |x|:ℂ) =
      ((1-b:ℝ):ℂ)*(displaced r x u - (chord r x:ℂ)) := by
    unfold zB base displaced chord
    rw [cos_abs];push_cast;ring
  rw [id,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (chord_change pr hu se small)
end Ordered
