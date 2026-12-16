module
public import Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

public abbrev F := ℝ → ℂ
@[expose] public def e (j : ℤ) : F := fun t => exp ((j:ℂ)*t*I)
@[expose] public def Z (j : ℤ) := e (2*j)
@[expose] public def ReF (p : F) (x : ℝ) := (p x).re
@[expose] public def ImF (p : F) (x : ℝ) := (p x).im
@[expose] public def fromR (u : ℝ → ℝ) : F := fun t => u t
@[expose] public def K (x : ℂ) : F := fun _ => x

@[simp] public theorem e0 : e 0 = 1 := by funext t; simp [e]
public theorem emul (j k : ℤ) : e j * e k = e (j+k) := by
  funext t; simp only [e,Pi.mul_apply,← exp_add,Int.cast_add]; congr 1; ring
@[simp] public theorem estar (j : ℤ) : star (e j) = e (-j) := by
  funext t
  simp [e,←exp_conj]
@[simp] public theorem z0 : Z 0 = 1 := by simp [Z]
public theorem zmul (j k : ℤ) : Z j * Z k = Z (j+k) := by rw [Z,Z,Z,emul,mul_add]
@[simp] public theorem zstar (j : ℤ) : star (Z j) = Z (-j) := by simp [Z]
public theorem zpow (i : ℕ) : (Z 1)^i = Z (i:ℤ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,ih,zmul,Nat.cast_succ]
public theorem znorm (i : ℤ) (x : ℝ) : normSq (Z i x) = 1 := by
  have g : Z i * star (Z i) = 1 := by rw [zstar,zmul,add_neg_cancel,z0]
  have y := congrFun g x
  simp only [Pi.mul_apply,Pi.star_apply,star_def,mul_conj,Pi.one_apply] at y
  exact_mod_cast y
@[simp] public theorem e1 (t : ℝ) : e 1 t = (Real.cos t : ℂ) + Real.sin t * I := by
  simp [e,exp_mul_I]
@[simp] public theorem eneg1 (t : ℝ) : e (-1) t = (Real.cos t : ℂ) - Real.sin t * I := by
  rw [← estar,Pi.star_apply,e1,star_def,map_add,map_mul,conj_ofReal,conj_ofReal,conj_I,mul_neg,sub_eq_add_neg]
public theorem z1 (t : ℝ) : Z 1 t = ((Real.cos t : ℂ) + Real.sin t*I)^2 := by
  change e (1+1) t = _
  rw [←emul,Pi.mul_apply,e1,sq]
public theorem zreal (t : ℝ) : (Z 1 t).re = Real.cos t ^2 - Real.sin t ^2 := by
  rw [z1,sq]; simp only [mul_re, add_re,add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im]; ring

private def charM (j : ℤ) : Multiplicative ℝ →* ℂ where
  toFun := fun x => e j x.toAdd
  map_one' := by simp [e]
  map_mul' := by
    intro x y
    change e j (x.toAdd+y.toAdd) = e j x.toAdd * e j y.toAdd
    simp only [e,ofReal_add,← exp_add]
    congr 1; ring

private theorem chars : Function.Injective charM := by
  intro i j h
  by_contra neq
  have nn : (i:ℂ)-(j:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast neq)
  let t : ℝ := Real.pi / ((i:ℝ)-j)
  have he : e i t = e j t := DFunLike.congr_fun h (Multiplicative.ofAdd t)
  have eq : e (i + -j) t = 1 := by
    rw [←emul, Pi.mul_apply,he,←Pi.mul_apply,emul,add_neg_cancel,e0]; rfl
  have no : e (i + -j) t = -1 := by
    unfold e t
    rw [←exp_pi_mul_I]
    push_cast
    congr 1
    rw [← sub_eq_add_neg]
    field_simp
  rw [no] at eq
  norm_num at eq

public theorem independent : LinearIndependent ℂ e :=
  (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp charM chars

public theorem prescribe (m : ℤ → ℂ) :
    ∃ G : F →ₗ[ℂ] ℂ, ∀ i, G (Z i) = m i := by
  have li : LinearIndependent ℂ Z := independent.comp (fun i : ℤ => 2*i) (by
    intro i j eq; dsimp at eq; omega)
  let l := (Finsupp.linearCombination ℂ m).comp li.repr
  obtain ⟨G,eq⟩ := l.exists_extend
  refine ⟨G,?_⟩
  intro i
  let xi : Submodule.span ℂ (Set.range Z) := ⟨Z i,Submodule.subset_span (Set.mem_range_self _)⟩
  have a := DFunLike.congr_fun eq xi
  change G (Z i) = Finsupp.linearCombination ℂ m (li.repr xi) at a
  rw [a,li.repr_eq_single i xi rfl,Finsupp.linearCombination_single,one_smul]

public abbrev Mean := F →ₗ[ℂ] ℂ
@[expose] public def RealM (M : Mean) := ∀ f : F, M (star f) = conj (M f)

public theorem realPrescribe (m : ℤ → ℂ) (sym : ∀ i, m (-i) = conj (m i)) :
    ∃ M : Mean, RealM M ∧ ∀ i, M (Z i) = m i := by
  obtain ⟨G,hG⟩ := prescribe m
  let M : Mean := {
    toFun := fun f => (G f + conj (G (star f)))/2
    map_add' := by intro f g; simp only [map_add,star_add]; ring
    map_smul' := by
      intro c f
      simp only [star_smul,star_def,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,RingHom.id_apply]
      ring }
  refine ⟨M,?_,?_⟩
  · intro f
    simp only [M,LinearMap.coe_mk,AddHom.coe_mk,star_star,map_div₀,map_add,
      starRingEnd_self_apply,map_ofNat]; ring
  · intro i
    simp only [M,LinearMap.coe_mk,AddHom.coe_mk,zstar,hG,sym,starRingEnd_self_apply]; ring
end
end Cubic
