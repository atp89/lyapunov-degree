module

public import AlignedPoly

@[expose] public section

open Finset Real OneWindow Collision Metric
open Balanced (Geometry L chord)
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m)) {e : ℝ}
def radius2 (s : ℝ) (i : Fin m) := rad (center g) g.r (circle s) i
theorem radial (s : ℝ) (i : Fin m) (hr : g.r i ≤ 1) :
    (g.d s i)^2 ≤ L * radius2 g s i ∧ radius2 g s i ≤ 2*(g.d s i)^2 := by
  have p := (g.circ i).pos
  have eq : circle (-(center g i))*circle s = circle (s-center g i) := by
    unfold circle;rw [←Complex.exp_add];congr 1;push_cast;ring
  have form : radius2 g s i = (g.r i)^2 + 2*(1+g.r i)*(1-cos (s-center g i)) := by
    unfold radius2 rad den
    rw [eq,←Complex.ofReal_one,←Complex.ofReal_add,Complex.sq_norm,Complex.normSq_sub,
      ←Complex.sq_norm,←Complex.sq_norm,circle_unit,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have ce : (circle (s-center g i)).re = cos (s-center g i) := Complex.exp_ofReal_mul_I_re _
    simp [ce];ring
  obtain ⟨_,u,v⟩ := compare g s i
  unfold Q chord at u v
  have pc := sub_nonneg.mpr (cos_le_one (s-center g i))
  rw [form]
  constructor
  · apply v.trans; apply mul_le_mul_of_nonneg_left _ (by unfold L;positivity)
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hr pc,sq_nonneg (g.r i)]
theorem unitTwin (s : ℝ) (i : Fin m) :
    ‖twin (center g) g.r i (circle s)‖ = ‖den (center g) g.r i (circle s)‖ := by
  have p := denom_pos (center g) g.r (fun j => (g.circ j).pos) i (circle s) (circle_unit s).le
  have v := congrArg norm (boundary (center g) g.r (circle s) (circle_unit s) i)
  rw [norm_mul,norm_mul,circle_unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq] at v
  exact mul_left_cancel₀ p.ne' v
theorem toneChange {s : ℝ} {w : ℂ} (h : ‖w-s‖ ≤ 1) :
    ‖tone w-circle s‖ ≤ 2*‖w-s‖ := by
  have p : ‖(w-s)*Complex.I‖ = ‖w-s‖ := by rw [norm_mul,Complex.norm_I,mul_one]
  have v := Complex.norm_exp_sub_one_le (x:=(w-s)*Complex.I) (p.trans_le h)
  have f : tone w-circle s = circle s*(Complex.exp ((w-s)*Complex.I)-1) := by
    unfold tone circle;rw [mul_sub,←Complex.exp_add,mul_one];congr 2;ring
  rw [f,norm_mul,circle_unit,one_mul];rwa [p] at v
def tolerance (e : ℝ) := 8*e*√L
theorem factors (hr : ∀ i,g.r i ≤ 1) (pe : 0 < e)
    (s : ℝ) (cap : 2*e*g.D s ≤ 1) {w : ℂ} (mem : w ∈ region g e s) (i : Fin m) :
    Rel (tolerance e) (den (center g) g.r i (tone w)) (den (center g) g.r i (circle s)) ∧
    Rel (tolerance e) (twin (center g) g.r i (tone w)) (twin (center g) g.r i (circle s)) := by
  rw [region,mem_ball,dist_eq_norm] at mem
  have hl : 0 < L := by unfold L;positivity
  have low : g.D s ≤ √L*‖den (center g) g.r i (circle s)‖ := by
    apply (g.near s i).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hl.le]
    exact (radial g s i (hr i)).1
  have v := toneChange (mem.le.trans cap)
  have cost : 2*‖tone w-circle s‖ ≤ tolerance e*‖den (center g) g.r i (circle s)‖ := by
    unfold tolerance;linarith only [v,mem,mul_le_mul_of_nonneg_left low pe.le]
  constructor
  · rw [Rel.iff,den,den,sub_sub_sub_cancel_left,←mul_sub,norm_mul,circle_unit,one_mul,norm_sub_rev]
    unfold den at cost
    linarith [norm_nonneg (tone w-circle s)]
  · rw [Rel.iff,unitTwin,twin,twin,sub_sub_sub_cancel_right,←mul_sub,norm_mul,
      ←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by have := (g.circ i).pos;positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith [hr i]) (norm_nonneg _)).trans cost
end Soft
