module

public import SoftPath
public import SpeedProfile

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e : ℝ}
def lift (s y : ℝ) : ℂ := s+(y:ℂ)*Complex.I
def region (g : Geometry (Fin m)) (e : ℝ) (s : ℝ) := ball (s:ℂ) (2*e*g.D s)
structure Phase (g : Geometry (Fin m)) (e a : ℝ) (V U : ℂ → ℂ) : Prop where
  pe : 0 < e
  pa : 0 < a
  per : Function.Periodic V ((2*π:ℝ):ℂ)
  unit : ∀ s : ℝ, ‖V s‖ = 1
  ode : ∀ s z, z ∈ region g e s → HasDerivAt V (Complex.I*U z*V z) z
  lower : ∀ s y, y ∈ Icc 0 (e*g.D s) → a*g.Y s ≤ (U (lift s y)).re*g.D s
variable {a : ℝ} {V U : ℂ → ℂ}
def rate (m : ℕ) (e a : ℝ) := a*thin m e/2
theorem thinPos (g : Geometry (Fin m)) (pe : 0 < e) : 0 < thin m e :=
  div_pos pe (zero_lt_one.trans_le (sc g))
theorem decay (P : Phase g e a V U) (s : ℝ) :
    ‖V (path g e s)‖ ≤ exp (-(2*rate m e a*g.Y s)) := by
  let l := e * height g s
  have pl : 0 < l := mul_pos P.pe (positive g s)
  have pd := posD g s
  have py := posY g s
  have v0 : ‖V (lift s 0)‖ = 1 := by simpa [lift] using P.unit s
  have le : l ≤ e*g.D s := mul_le_mul_of_nonneg_left (size g s).1 P.pe.le
  have ode (y : ℝ) (h : y ∈ Icc 0 l) :
      HasDerivAt (fun t => V (lift s t)) (-(U (lift s y))*V (lift s y)) y := by
    have mem : lift s y ∈ region g e s := by
      unfold region lift
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg h.1]
      nlinarith only [h.2,le,mul_pos P.pe pd]
    have hl : HasDerivAt (lift s) Complex.I y := by
      unfold lift
      simpa using (((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add (s:ℂ))
    convert (P.ode s _ mem).comp y hl using 1
    · rfl
    linear_combination -(U (lift s y)*V (lift s y))*Complex.I_sq
  have lo (y : ℝ) (h : y ∈ Icc 0 l) : a*g.Y s/g.D s ≤ (U (lift s y)).re := by
    exact (div_le_iff₀ pd).mpr (P.lower s y ⟨h.1,h.2.trans le⟩)
  apply (Balanced.vertical pl.le (fun t => V (lift s t)) (fun t => U (lift s t)) v0 ode lo).trans
  rw [exp_le_exp,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ pd]
  unfold rate
  have th : thin m e * g.D s ≤ l := thickness g e P.pe s
  linarith only [mul_le_mul_of_nonneg_left th (mul_pos P.pa py).le]
theorem phaseLocal (P : Phase g e a V U) : Local g e V :=
  ⟨P.per,fun s z hz => (P.ode s z hz).differentiableAt.differentiableWithinAt⟩
end Soft
