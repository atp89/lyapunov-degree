module
public import Cartesian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Set
open scoped ComplexConjugate
noncomputable section

/-- The nonnegative branch of the two algebraic parameters. -/
@[expose] public def Params (b m w : ℝ) :=
  m ∈ Icc (0:ℝ) 1 ∧ b^2*(1-m)^3 = 1 ∧ 0 ≤ w ∧ w^2=m^3

public theorem paramsExist {b : ℝ} (hb : 1 ≤ b) : ∃ m w, Params b m w := by
  have b2 : 1 ≤ b^2 := by nlinarith
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun x : ℝ => b^2*x^3) (Icc 0 1) from
      (continuous_const.mul (continuous_id.pow 3)).continuousOn)
    (show 1 ∈ Icc (b^2*0^3) (b^2*1^3) by simpa [Set.mem_Icc] using b2)
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  exact ⟨1-x,Real.sqrt ((1-x)^3),⟨hy,sub_le_self _ hx.1⟩,
    by rw [sub_sub_cancel]; exact e,Real.sqrt_nonneg _,Real.sq_sqrt (by positivity)⟩

public theorem paramsUnique {b m w m' w' : ℝ} (hb : 1 ≤ b)
    (a : Params b m w) (a' : Params b m' w') : m = m' ∧ w = w' := by
  have pos : 0 < b := by linarith
  have e := mul_left_cancel₀ (show b^2 ≠ 0 by positivity) (a.2.1.trans a'.2.1.symm)
  have u : 0 ≤ 1-m := sub_nonneg.mpr a.1.2
  have v : 0 ≤ 1-m' := sub_nonneg.mpr a'.1.2
  have me : m=m' := by
    rcases lt_trichotomy (1-m) (1-m') with l|l|l
    · exact False.elim ((pow_lt_pow_left₀ l u (by decide : 3 ≠ 0)).ne e)
    · linarith
    · exact False.elim ((pow_lt_pow_left₀ l v (by decide : 3 ≠ 0)).ne e.symm)
  subst m'
  exact ⟨rfl,by nlinarith [a.2.2.1,a'.2.2.1,a.2.2.2,a'.2.2.2]⟩

/-- Uniform in 1 ≤ b ≤ B. A is the physical radial damping. The parameter
d is its excess over b*w, divided by b. -/
public theorem physical_law (B : ℝ) (hB : 1 ≤ B) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ (b m w A : ℝ), 1 ≤ b → b ≤ B → Params b m w →
      let d := (A-b*w)/b
      0 < d → d ≤ 1 →
      ∃ D : ℕ, Cartesian D A b ∧ (∀ j, Cartesian j A b → D ≤ j) ∧
        lo*(d^2+m^3) ≤ d^10*(D:ℝ)^8 ∧
        d^10*(D:ℝ)^8 ≤ hi*(d^2+m^3) := by
  have bp : 0 < B := by linarith
  let α := 1/(2*B^2)
  have ap : 0 < α := by unfold α; positivity
  have a1 : α ≤ 1 := by unfold α; rw [div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨lo,hi,lp,hp,f⟩ := degree_law α ap a1
  refine ⟨lo,hi,lp,hp,?_⟩
  intro b m w A hb hu a d hd du
  have pos : 0 < b := by linarith
  obtain ⟨⟨m0,m1⟩,rel,w0,we⟩ := a
  have rr : 1/b^2 = (1-m)^3 := by rw [div_eq_iff (by positivity),mul_comm]; exact rel.symm
  have low : 2*α ≤ (1-m)^3 := by
    rw [←rr,show 2*α = 1/B^2 by unfold α; field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have small : (1-m)^3 ≤ 1-m := by nlinarith [mul_nonneg m0 (sq_nonneg (1-m))]
  have cc : (2/b)^2 = 4*(1-m)^3 := by rw [←rr]; field_simp; ring
  obtain ⟨D,s,min,l,u⟩ := f m (2/b) w d m0 (low.trans small) (by linarith)
    (by positivity) cc w0 we hd du
  have same (k : ℕ) : Cartesian k A b ↔ Strict k (2/b) (w+d) := by
    have e : b*(w+d) = A := by unfold d; field_simp; ring
    exact e ▸ cartesian_iff k (w+d) pos
  exact ⟨D,(same _).mpr s,fun j h => min j ((same _).mp h),l,u⟩

end
end Cubic
