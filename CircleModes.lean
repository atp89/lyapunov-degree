module

public import StripSum
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e r : ℝ} {F : ℂ → ℂ}
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
def back (z : ℂ) := tone (-z)
theorem backP : Function.Periodic back ((2*π:ℝ):ℂ) := by
  intro t; unfold back; rw [neg_add]; exact toneP.neg _
theorem both (h : Local g e F) (pe : 0 < e) (pr : 0 < r) (tiny : ∀ s,r ≤ g.D s) :
    Summable (fun k => ‖moment F tone k‖) ∧ Summable (fun k => ‖moment F back k‖) := by
  have sm (s) : e*r < 2*e*g.D s := by nlinarith [mul_pos pe pr,mul_le_mul_of_nonneg_left (tiny s) pe.le]
  have st : exp (-(e*r)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos pe pr))
  constructor
  · apply stripSummable h pe _ toneP (by unfold tone;fun_prop) (y:=e*r)
      (fun s => by rw [abs_of_pos (mul_pos pe pr)];exact sm s) (exp_pos _).le st
    intro s
    simp [tone,lift,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  · apply stripSummable h pe _ backP (by unfold back tone;fun_prop) (y:=-(e*r))
      (fun s => by rw [abs_neg,abs_of_pos (mul_pos pe pr)];exact sm s) (exp_pos _).le st
    intro s
    simp [back,tone,lift,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem periodicReal (h : Local g e F) : Function.Periodic (fun t : ℝ => F t) (2*π) := by
  intro t;simp only [Complex.ofReal_add,h.1 t]
def onCircle (h : Local g e F) (pe : 0 < e) : C(AddCircle (2*π),ℂ) :=
  ⟨(periodicReal h).lift,by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
    exact realCont h pe⟩
theorem onReal (h : Local g e F) (pe : 0 < e) (s : ℝ) :
    onCircle h pe (s:AddCircle (2*π)) = F s := (periodicReal h).lift_coe s
theorem modeNat (s : ℝ) (n : ℕ) :
    fourier (n:ℤ) (s:AddCircle (2*π)) = tone s ^ n := by
  rw [fourier_coe_apply,tone,←Complex.exp_nat_mul]
  congr 1; push_cast
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
theorem modeNeg (s : ℝ) (n : ℕ) :
    fourier (-(n:ℤ)) (s:AddCircle (2*π)) = back s ^ n := by
  rw [fourier_coe_apply,back,tone,←Complex.exp_nat_mul]
  congr 1;push_cast
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
theorem coeffRep (h : Local g e F) (pe : 0 < e) (i : ℤ) :
    fourierCoeff (onCircle h pe) i =
      ∫ s in (0:ℝ)..2*π, normal*F s * fourier (-i) (s:AddCircle (2*π)) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,Complex.real_smul,one_div,
    Complex.ofReal_inv,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [smul_eq_mul,onReal,normal];ring
theorem cfPos (h : Local g e F) (pe : 0 < e) (k : ℕ) :
    fourierCoeff (onCircle h pe) (k:ℤ) = moment F back k := by
  simp only [coeffRep h pe,modeNeg,moment]
theorem cfNeg (h : Local g e F) (pe : 0 < e) (k : ℕ) :
    fourierCoeff (onCircle h pe) (-(k:ℤ)) = moment F tone k := by
  simp only [coeffRep h pe,neg_neg,modeNat,moment]
end Soft
