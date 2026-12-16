module
public import Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

@[expose] public def L (n : ℕ) (C z : ℝ) (p : F) :=
  K (n:ℂ)*((Z 1+Z (-1))*p - K (2*z)*p) + K (C/2)*deriv p
@[expose] public def Moments (n : ℕ) (C z : ℝ) (M : Mean) :=
  ∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n →
    M ((Z 1 + Z (-1)) * Z i) = (2*z - I*(C:ℂ)*i/n) * M (Z i)
@[expose] public def PD (n : ℕ) (M : Mean) :=
  ∀ p : F, AP n p → p ≠ 0 → 0 < (M (p * star p)).re

variable {n : ℕ} {C z : ℝ} {M : Mean} {p q : F}

public theorem lAdd (f : Differentiable ℝ p) (g : Differentiable ℝ q) :
    L n C z (p+q) = L n C z p + L n C z q := by
  have eq : deriv (p+q) = deriv p + deriv q := by
    funext x; exact ((f x).hasDerivAt.add (g x).hasDerivAt).deriv
  unfold L; rw [eq]; ring

public theorem lScale (f : Differentiable ℝ p) (c : ℂ) :
    L n C z (K c*p) = K c*L n C z p := by
  have eq : deriv (K c*p) = K c*deriv p := by
    funext x; exact ((f x).hasDerivAt.const_mul c).deriv
  unfold L; rw [eq]; ring

public theorem derivZ (i : ℤ) : deriv (Z i) = K (2*i*I)*Z i := by
  funext t; rw [(zd i t).deriv,mul_comm]; rfl

public theorem momentIff (hn : 0 < n) (i : ℤ) :
    M (L n C z (Z i)) = 0 ↔
      M ((Z 1 + Z (-1))*Z i) = (2*z-I*(C:ℂ)*i/n)*M (Z i) := by
  unfold L; rw [derivZ,map_add,mk,mk,map_sub,mk,mk]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h; rw [h]; field_simp; ring

public theorem annihilate (hn : 0 < n) (mom : Moments n C z M) (h : Band n p) :
    M (L n C z p) = 0 := by
  induction h with
  | zero =>
    have eq : deriv (0:F) = 0 := by funext x; exact (hasDerivAt_const x (0:ℂ)).deriv
    simp [L,eq]
  | mono i a b => exact (momentIff hn i).mpr (mom i a b)
  | add f g h k => rw [lAdd f.diff g.diff,map_add,h,k,add_zero]
  | scale c f h => rw [lScale f.diff,mk,h,mul_zero]

public theorem bandL (h : Band n p) : Band (n+1) (L n C z p) := by
  induction h with
  | zero =>
    have eq : deriv (0:F) = 0 := by funext x; exact (hasDerivAt_const x (0:ℂ)).deriv
    simp [L,eq]; exact .zero
  | mono i a b =>
    have u : Band (n+1) (Z i) := .mono _ (by omega) (by omega)
    rw [L,derivZ,add_mul,zmul,zmul]
    exact .add (.scale _ (.sub (.add (.mono _ (by omega) (by omega))
      (.mono _ (by omega) (by omega))) (u.scale _))) (.scale _ (u.scale _))
  | add f g h k => rw [lAdd f.diff g.diff]; exact .add h k
  | scale c f h => rw [lScale f.diff]; exact .scale _ h

public theorem formL {u v} (h : Form (2*n) u v) :
    L n C z (fromR (traceFn u)) = -fromR (res (2*n) C z u v) := by
  funext t
  have a : deriv (fromR (traceFn u)) t = (traceFn v t:ℂ) := (angular h t).ofReal_comp.deriv
  have b : Z 1 t + Z (-1) t = 2*((Real.cos t:ℂ)^2 - (Real.sin t:ℂ)^2) := by
    rw [←zstar,Pi.star_apply,star_def,add_conj,zreal]
    push_cast; ring
  simp only [L,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,a,b,K,Pi.neg_apply,fromR,traceFn,res,J]
  push_cast; ring

public theorem formsKill (hn : 0 < n) :
    Moments n C z M ↔ ∀ u v, Form (2*n) u v → M (fromR (res (2*n) C z u v)) = 0 := by
  constructor
  · intro mom u v h
    have a := annihilate hn mom (bandTrace h)
    rwa [formL h,map_neg,neg_eq_zero] at a
  intro kill i a b
  obtain ⟨⟨u,v,f,h⟩,⟨t,w,g,k⟩⟩ := waveRep n i a b
  have eq : Z i = fromR (traceFn u) + K I*fromR (traceFn t) := by
    rw [h,k]; funext x
    simp only [Pi.mul_apply,Pi.add_apply,fromR,ReF,ImF,K]
    rw [mul_comm I,re_add_im]
  apply (momentIff hn i).mp
  rw [eq,lAdd (bandTrace f).diff ((bandTrace g).scale I).diff,lScale (bandTrace g).diff,
    map_add,mk,formL f,formL g,map_neg,map_neg,kill _ _ f,kill _ _ g]; ring

end
end Cubic
