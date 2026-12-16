module

public import ModesLaw
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

open Collision Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw.Tail
def eval (r : ℝ) (x : E) (t : ℝ) := wave (read r x) t
theorem vel (t : ℝ) : ∃ v, HasDerivAt diskArg v t ∧ ‖v‖ = 2 := by
  have a : HasDerivAt circle (circle t*Complex.I) t := by
    have q := ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp
    simp only [Complex.ofReal_one,one_mul] at q
    exact q
  exact ⟨_,a.pow 2,by simp [circle_unit]⟩
theorem element (a : ℕ → ℂ) (i : ℕ) (t : ℝ) :
    ∃ z, HasDerivAt (fun y => a i*neg y i) z t ∧ ‖z‖ = 2*(i+1:ℝ)*‖a i‖ := by
  obtain ⟨v,hv,nv⟩ := vel t
  have p : HasDerivAt (fun y => conj (diskArg y)) (conj v) t := hv.star
  refine ⟨_,(p.pow (i+1)).const_mul (a i),?_⟩
  simp only [norm_mul,norm_pow,Complex.norm_conj,arg_unit,nv,Complex.norm_natCast,one_pow]
  push_cast;ring
theorem evalD {r : ℝ} (pr : 0 < r) (x : E) (t : ℝ) :
    ‖eval r x t‖ ≤ ‖x‖ ∧ ∃ z, HasDerivAt (eval r x) z t ∧ ‖z‖ ≤ (2/r)*‖x‖ := by
  obtain ⟨ha,hb⟩ := read_sums pr x
  refine ⟨(magnitude ha t).trans hb,?_⟩
  choose D der eq using element (read r x)
  have bd (i : ℕ) (y) : ‖D i y‖ ≤ 2/r * ‖x i‖ := by
    rw [eq,←read_norm pr x i,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [w,div_mul_eq_mul_div,le_div_iff₀ pr];linarith
  have sm := (summable x).mul_left (2/r)
  have v := hasDerivAt_tsum (g:=fun i y => read r x i * neg y i) sm der bd (series ha t) t
  have u := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => bd i t) sm
  refine ⟨_,v,(norm_tsum_le_tsum_norm u).trans ?_⟩
  have cmp := u.tsum_le_tsum (fun i => bd i t) sm
  rwa [tsum_mul_left,normal] at cmp
def rate (v W : ℝ → ℂ) (r t : ℝ) :=
  2*((‖deriv v t‖*‖W t‖ + ‖deriv W t‖) + ‖W t‖*(2/r))
theorem partD {r : ℝ} (pr : 0 < r) (v W : ℝ → ℂ)
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ W) (uv : ∀ t, ‖v t‖ = 1)
    (x : E) (t : ℝ) :
    let f := fun y => part (v y) (W y*eval r x y)
    DifferentiableAt ℝ f t ∧ deriv f t ≤ ‖x‖*rate v W r t := by
  intro f
  obtain ⟨ev,z,hz,bz⟩ := evalD pr x t
  have a : HasDerivAt (fun y => conj (v y)) (conj (deriv v t)) t := (hv t).hasDerivAt.star
  have b := a.mul ((hw t).hasDerivAt.mul hz)
  have c := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t b).const_mul (2:ℝ)
  let d := conj (deriv v t)*(W t*eval r x t)+conj (v t)*(deriv W t*eval r x t+W t*z)
  have h : HasDerivAt f (2*d.re) t := c
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm d) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold d rate
  have s := norm_add_le (conj (deriv v t)*(W t*eval r x t)) (conj (v t)*(deriv W t*eval r x t+W t*z))
  simp only [norm_mul,Complex.norm_conj,uv,one_mul] at s
  have q := norm_add_le (deriv W t*eval r x t) (W t*z)
  rw [norm_mul,norm_mul] at q
  linarith only [s,q,mul_le_mul_of_nonneg_left ev (norm_nonneg (deriv W t)),
    mul_le_mul_of_nonneg_left ev (mul_nonneg (norm_nonneg (deriv v t)) (norm_nonneg (W t))),
    mul_le_mul_of_nonneg_left bz (norm_nonneg (W t))]
end DegreeLaw.Tail
