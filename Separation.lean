module
public import Sign
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section
open Set Module
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem gauge (T : E →ₗ[ℝ] (ℝ → ℝ)) (inj : Function.Injective T) :
    ∃ G : E →ₗ[ℝ] ℝ, ∀ x : E, (∀ t, 0 ≤ T x t) → ‖x‖ ≤ G x := by
  classical
  letI := FiniteDimensional.proper_real E
  let eval (t : ℝ) : E →ₗ[ℝ] ℝ := (LinearMap.proj t).comp T
  have cl : IsClosed {x | ∀ t, 0 ≤ T x t} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_const (eval t).continuous_of_finiteDimensional
  let S := Metric.sphere (0:E) 1 ∩ {x | ∀ t, 0 ≤ T x t}
  have comp : IsCompact S := (isCompact_sphere _ _).inter_right cl
  let test (p : ℝ × ℝ) := |p.1| • eval p.2
  let U (p : ℝ × ℝ) := {x : E | 1 < test p x}
  have op (p : ℝ × ℝ) : IsOpen (U p) :=
    isOpen_lt continuous_const (test p).continuous_of_finiteDimensional
  have cover : S ⊆ ⋃ p, U p := by
    intro x hx
    have nr : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.1
    have pos : ∃ t, 0 < T x t := by
      by_contra! h
      have z : T x = T 0 := by
        rw [map_zero]; funext t; exact le_antisymm (h t) (hx.2 t)
      simp [inj z] at nr
    obtain ⟨t,ht⟩ := pos
    refine mem_iUnion.mpr ⟨(2/T x t,t),?_⟩
    change 1 < |2/T x t| * T x t
    rw [abs_of_pos (by positivity),div_mul_cancel₀ _ ht.ne']; norm_num
  obtain ⟨A,hA⟩ := comp.elim_finite_subcover U op cover
  let G := ∑ p ∈ A, test p
  refine ⟨G,?_⟩
  intro x hx
  by_cases z : x = 0
  · simp [z]
  have np := norm_pos_iff.mpr z
  let y := ‖x‖⁻¹ • x
  have hy : ∀ t, 0 ≤ T y t := by
    intro t; simp only [y,map_smul,Pi.smul_apply,smul_eq_mul]; exact mul_nonneg (by positivity) (hx t)
  have ys : y ∈ S := ⟨by simp [Metric.mem_sphere,y,norm_smul,abs_of_pos np,np.ne'],hy⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hA ys)
  obtain ⟨pa,g⟩ := mem_iUnion.mp hp
  have nonneg (q : ℝ × ℝ) (_ : q ∈ A) : 0 ≤ test q y := mul_nonneg (abs_nonneg _) (hy q.2)
  have a : 1 ≤ G y := by
    unfold G; rw [LinearMap.sum_apply]
    exact (show 1 < test p y from g).le.trans (Finset.single_le_sum nonneg pa)
  rw [show y = ‖x‖⁻¹ • x from rfl,map_smul,smul_eq_mul,le_inv_mul_iff₀ np,mul_one] at a
  exact a

public theorem separate (T R : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ T] (sub : R ≤ T)
    (miss : ∀ f ∈ R, (∀ t, 0 ≤ f t) → f = 0) :
    ∃ F : (ℝ → ℝ) →ₗ[ℝ] ℝ, (∀ f ∈ R, F f = 0) ∧
      ∀ f ∈ T, (∀ t, 0 ≤ f t) → f ≠ 0 → 0 < F f := by
  classical
  let E := Fin (finrank ℝ T) → ℝ
  let equiv : T ≃ₗ[ℝ] E := (finBasis ℝ T).equivFun
  let M := T.subtype.comp equiv.symm.toLinearMap
  have inj : Function.Injective M := T.subtype_injective.comp equiv.symm.injective
  obtain ⟨G,hG⟩ := gauge M inj
  let S : Set E := {x | (∀ t, 0 ≤ M x t) ∧ G x = 1}
  have cls : IsClosed S := by
    have cl : IsClosed {x | ∀ t, 0 ≤ M x t} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun t => isClosed_le continuous_const
        ((LinearMap.proj t).comp M).continuous_of_finiteDimensional
    exact cl.inter (isClosed_eq G.continuous_of_finiteDimensional continuous_const)
  have comp : IsCompact S := (isCompact_closedBall (0:E) 1).of_isClosed_subset cls (by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]; exact (hG x hx.1).trans hx.2.le)
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb ab
    constructor
    · intro t
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 t)) (mul_nonneg hb (hy.1 t))
    · rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,ab]
  have dis : Disjoint (R : Set (ℝ → ℝ)) (M '' S) := by
    rw [Set.disjoint_left]
    rintro _ hR ⟨x,hx,rfl⟩
    have eq := inj ((miss (M x) hR hx.1).trans (map_zero M).symm)
    have one := hx.2
    rw [eq,map_zero] at one
    exact zero_ne_one one
  letI : FiniteDimensional ℝ R := FiniteDimensional.of_injective
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  obtain ⟨F,u,v,h1,h2,h3⟩ := geometric_hahn_banach_closed_compact R.convex
    R.closed_of_finiteDimensional (cv.linear_image M) (comp.image M.continuous_of_finiteDimensional) dis
  have pos : 0 < v := by
    have g := h1 _ R.zero_mem
    rw [map_zero] at g; exact g.trans h2
  refine ⟨F.toLinearMap,?_,?_⟩
  · intro f hf
    change F f = 0
    by_contra h
    have g := h1 _ (R.smul_mem (u / F f) hf)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at g
    exact lt_irrefl _ g
  · intro f hf nn nz
    let x := equiv ⟨f,hf⟩
    have eq : M x = f := by simp [M,x]
    have np : 0 < ‖x‖ := norm_pos_iff.mpr (fun z => nz (by rw [←eq,z,map_zero]))
    have gp : 0 < G x := np.trans_le (hG x (by rw [eq]; exact nn))
    have y : (G x)⁻¹ • x ∈ S := by
      constructor
      · intro t
        rw [map_smul,eq,Pi.smul_apply,smul_eq_mul]
        exact mul_nonneg (by positivity) (nn t)
      · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ gp.ne']
    have yes := pos.trans (h3 _ ⟨_,y,rfl⟩)
    rw [map_smul,eq,map_smul,smul_eq_mul] at yes
    exact pos_of_mul_pos_right yes (by positivity : 0 ≤ (G x)⁻¹)
end
end Cubic
