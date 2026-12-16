module

public import ContinuePhase

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered.Frame
variable {m : ℕ} (f : Frame m) {q g e u l b a A M : ℝ}
/-- If no core is active, the unperturbed profile already has a fixed floor.
Interpolate *after* obtaining fixed bounds, so no inverse fading factor occurs. -/
theorem fading (x : Fin m → ℝ) (sx : ∀ i, f.s i = |x i|)
    (c : f.Cut q g) (pa : 0 < a) (ha : a ≤ A) (pl : 0 < l)
    (budget : l*(m*(C*4^m)) ≤ a/(2*(9*J)^m))
    (pe : 0 < e) (se : 2*e ≤ 1) (tiny : 24*e*L ≤ 1)
    (hu : |u| ≤ 1) (small : ∀ i, |u| ≤ e*f.d i)
    (Z : ℂ) (pz : ‖Z‖ ≤ M) (pm : 0 ≤ M) (az : ‖Z-(A:ℂ)‖ ≤ M*e)
    (room : loss m M l * e ≤ floorK m a q l/2)
    (pb : 0 ≤ b) (bl : b ≤ l) (onCore : (∃ i, f.core i) → b=l) :
    floorK m a q l/2 * f.S ≤ (f.complexU x Z q b u).re := by
  have full := f.complex_positive x sx c pa ha pl budget pe se tiny hu small Z pz pm az room
  by_cases core : ∃ i, f.core i
  · rw [onCore core];exact full
  have ps := f.spos
  have pj := jp
  have low : floorK m a q l*f.S ≤ A*f.B := by
    have d := mul_le_mul_of_nonneg_left (f.outside (not_exists.mp core))
      (show 0 ≤ a/(2*(9*J)^m) by positivity)
    have h : 2*(a/(2*(9*J)^m)*((9*J)^m*f.B)) = a*f.B := by field_simp
    have fl : floorK m a q l ≤ a/(2*(9*J)^m) := min_le_left _ _
    linarith only [h,d,mul_le_mul_of_nonneg_right ha f.bnn,mul_le_mul_of_nonneg_right fl ps.le,
      mul_pos (floorK_pos (m:=m) pa c.pq pl) ps]
  have z := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (f.baseZ x sx pe (by linarith) hu small Z pz pm az))
  rw [Complex.sub_re,←Complex.ofReal_mul,Complex.ofReal_re] at z
  have k : M*13^m+M ≤ loss m M l := by
    have := qp;unfold loss; exact le_add_of_nonneg_right (by positivity)
  have zero : floorK m a q l/2 * f.S ≤ (f.complexU x Z q 0 u).re := by
    simp only [complexU,Complex.ofReal_zero,zero_mul,add_zero]
    linarith only [low,z,mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right k pe.le).trans room) ps.le]
  have interp : (l:ℂ)*f.complexU x Z q b u =
      ((l-b:ℝ):ℂ)*f.complexU x Z q 0 u + (b:ℂ)*f.complexU x Z q l u := by
    unfold complexU;push_cast;ring
  have id := congrArg Complex.re interp
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at id
  apply le_of_mul_le_mul_left _ pl
  linarith only [id,mul_le_mul_of_nonneg_left full pb,mul_le_mul_of_nonneg_left zero (sub_nonneg.mpr bl)]
end Ordered.Frame
