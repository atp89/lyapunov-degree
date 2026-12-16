module
public import CubicMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

private def space (n : ℕ) :=
  Submodule.span ℝ (((fun i => ReF (Z i)) '' Set.Icc (-(n:ℤ)) n) ∪
    ((fun i => ImF (Z i)) '' Set.Icc (-(n:ℤ)) n))
private instance (n : ℕ) : FiniteDimensional ℝ (space n) :=
  Module.Finite.span_of_finite ℝ (((Set.finite_Icc _ _).image _).union ((Set.finite_Icc _ _).image _))

private theorem scaleRe (c : ℂ) (p : F) :
    ReF (K c*p) = c.re • ReF p - c.im • ImF p := by
  funext x; simp only [ReF,K,ImF,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_re]
private theorem scaleIm (c : ℂ) (p : F) :
    ImF (K c*p) = c.re • ImF p + c.im • ReF p := by
  funext x; simp only [ReF,K,ImF,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_im]

private theorem mem {n} {p : F} (h : Band n p) :
    ReF p ∈ space n ∧ ImF p ∈ space n := by
  induction h with
  | zero => exact ⟨(space n).zero_mem,(space n).zero_mem⟩
  | mono i a b =>
    exact ⟨Submodule.subset_span (Or.inl ⟨i,⟨a,b⟩,rfl⟩),
      Submodule.subset_span (Or.inr ⟨i,⟨a,b⟩,rfl⟩)⟩
  | add _ _ u v => exact ⟨(space n).add_mem u.1 v.1,(space n).add_mem u.2 v.2⟩
  | scale c _ u =>
    rw [scaleRe,scaleIm]
    exact ⟨(space n).sub_mem ((space n).smul_mem _ u.1) ((space n).smul_mem _ u.2),
      (space n).add_mem ((space n).smul_mem _ u.2) ((space n).smul_mem _ u.1)⟩

private def imageL (n : ℕ) (C z : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ u v, Form (2*n) u v ∧ res (2*n) C z u v = f}
  zero_mem' := ⟨_,_,Form.zero _,by funext; simp [res,J]⟩
  add_mem' := by
    rintro _ _ ⟨u,v,h,rfl⟩ ⟨a,b,g,rfl⟩
    exact ⟨_,_,h.add g,by funext; simp only [res,J,Pi.add_apply]; ring⟩
  smul_mem' := by
    rintro c _ ⟨u,v,h,rfl⟩
    have q := (Form.const c).mul h
    rw [zero_add] at q
    exact ⟨_,_,q,by funext; simp only [res,J,Pi.smul_apply,smul_eq_mul]; ring⟩

private def cm (G : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Mean where
  toFun := fun p => ⟨G (ReF p),G (ImF p)⟩
  map_add' := by
    intro p q
    change (⟨G (ReF p + ReF q),G (ImF p + ImF q)⟩:ℂ) = _
    rw [map_add,map_add]; rfl
  map_smul' := by
    intro c p
    change (⟨G (ReF (K c*p)),G (ImF (K c*p))⟩:ℂ) = c * _
    rw [scaleRe,scaleIm,map_sub,map_add]
    simp only [map_smul,smul_eq_mul]; apply Complex.ext <;> simp only [mul_re,mul_im]

private theorem cmreal (G : (ℝ → ℝ) →ₗ[ℝ] ℝ) : RealM (cm G) := by
  intro p
  change (⟨G (ReF p),G (-ImF p)⟩:ℂ) = _
  rw [map_neg]; rfl

private theorem cmr (G : (ℝ → ℝ) →ₗ[ℝ] ℝ) (p : ℝ → ℝ) :
    cm G (fromR p) = (G p:ℂ) := by
  change (⟨G p,G 0⟩:ℂ) = _
  rw [map_zero]; rfl

public theorem dualExists {n : ℕ} {C z : ℝ} (hn : 0 < n)
    (miss : ¬ HasResidual (2*n) C z) :
    ∃ M : Mean, RealM M ∧ M 1 = 1 ∧ Moments n C z M ∧ PD (n+1) M := by
  have sub : imageL n C z ≤ space (n+1) := by
    rintro _ ⟨u,v,h,rfl⟩
    have g := (bandL (C:=C) (z:=z) (bandTrace h)).neg
    rw [formL h,neg_neg] at g
    exact (mem g).1
  obtain ⟨G,kill,pos⟩ := separate _ _ sub (by
    rintro _ ⟨u,v,h,rfl⟩ a
    funext x
    exact le_antisymm (le_of_not_gt (fun b => miss ⟨_,_,h,a,x,b⟩)) (a x))
  have gp : 0 < G 1 := pos 1 (mem (n:=n+1) (.one (by omega) (by omega))).1
    (fun _ => zero_le_one) one_ne_zero
  let H := (G 1)⁻¹ • G
  refine ⟨cm H,cmreal _,?_,(formsKill hn).mpr ?_,?_⟩
  · change cm H (fromR 1) = _
    rw [cmr]; simp [H,gp.ne']
  · intro u v h
    rw [cmr]; simp [H,kill _ (show res (2*n) C z u v ∈ imageL n C z from ⟨_,_,h,rfl⟩)]
  · intro p h ne
    change 0 < (G 1)⁻¹ * G (ReF (p*star p))
    apply mul_pos (inv_pos.mpr gp)
    have val (x : ℝ) : ReF (p*star p) x = normSq (p x) := by
      simp only [ReF,Pi.mul_apply,Pi.star_apply,star_def,mul_conj,ofReal_re]
    apply pos _ (mem (sqBand h)).1 (fun t => (val t).symm ▸ normSq_nonneg _)
    intro eq
    apply ne; funext t
    apply normSq_eq_zero.mp
    rw [←val,eq]; rfl

end
end Cubic
