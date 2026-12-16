module

public import SoftRadius

@[expose] public section

open Balanced Real Finset OneWindow
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m))
def G (t : ℝ) := ∑ i, sin (t-center g i)/(Q g t i)^2
def slope (t : ℝ) := G g t / (√(H g t)*H g t)
theorem qprime (t : ℝ) (i : Fin m) :
    HasDerivAt (fun s => Q g s i) (2*sin (t-center g i)) t := by
  have a := (hasDerivAt_id' t).sub_const (center g i)
  simpa [Q,chord] using ((a.cos.const_sub 1).const_mul 2).const_add ((g.r i)^2)
theorem hprime (t : ℝ) : HasDerivAt (H g) (-2*G g t) t := by
  unfold H G; rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (qprime g t i).inv (compare g t i).1.ne' using 1
  ring
theorem derivative (t : ℝ) : HasDerivAt (height g) (slope g t) t := by
  have h := hp g t
  have q := ((hprime g t).sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne'
  convert q using 1
  · rfl
  unfold slope; rw [Real.sq_sqrt h.le];ring
theorem smooth : ContDiff ℝ ⊤ (height g) := by
  have hc : ContDiff ℝ ⊤ (H g) := by
    unfold H; apply ContDiff.sum
    intro i _
    apply ContDiff.inv
    · change ContDiff ℝ ⊤ (fun t => Q g t i); unfold Q chord; fun_prop
    · exact fun t => (compare g t i).1.ne'
  exact (hc.sqrt (fun t => (hp g t).ne')).inv (fun t => (Real.sqrt_pos.mpr (hp g t)).ne')
theorem slCont : Continuous (slope g) := by
  have f : slope g = deriv (height g) := funext fun t => (derivative g t).deriv.symm
  rw [f];exact (smooth g).continuous_deriv (by simp)
theorem bound (t : ℝ) : |slope g t| ≤ 1 := by
  have h := hp g t
  have w (i : Fin m) : |sin (t-center g i)/(Q g t i)^2| ≤ √(H g t)*(Q g t i)⁻¹ := by
    have q := (compare g t i).1
    have low : Q g t i ≤ H g t * Q g t i^2 := by
      convert mul_le_mul_of_nonneg_right (hit g t i) (sq_nonneg (Q g t i)) using 1
      field_simp
    have p : sin (t-center g i)^2 ≤ Q g t i := by
      unfold Q chord
      nlinarith [sin_sq_add_cos_sq (t-center g i),sq_nonneg (g.r i),sq_nonneg (1-cos (t-center g i))]
    have a : |sin (t-center g i)| ≤ √(H g t) * Q g t i := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow,Real.sq_sqrt h.le];exact p.trans low
    rw [abs_div,abs_of_pos (sq_pos_of_pos q)]
    field_simp
    simpa only [mul_comm] using a
  unfold slope
  rw [abs_div,abs_of_pos (by positivity : 0 < √(H g t)*H g t),div_le_one (by positivity)]
  unfold G
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) (fun i _ => w i)).trans
  rw [←mul_sum];exact le_rfl
theorem periodic : Function.Periodic (height g) (2*π) := by
  intro t
  have e (i : Fin m) : Q g (t+2*π) i = Q g t i := by
    unfold Q chord; rw [show t+2*π-center g i = t-center g i+2*π by ring,cos_add_two_pi]
  simp only [height,H,e]
end Soft
