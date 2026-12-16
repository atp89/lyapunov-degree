module
public import Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Finite sums of ordinary degree-k monomials with real coefficients. -/
public inductive Binary : ℕ → (ℝ → ℝ → ℝ) → Prop where
  | zero (k : ℕ) : Binary k (fun _ _ => 0)
  | term (c : ℝ) (i j : ℕ) : Binary (i+j) (fun x y => c*x^i*y^j)
  | add {k : ℕ} {u w : ℝ → ℝ → ℝ} :
      Binary k u → Binary k w → Binary k (fun x y => u x y+w x y)

/-- An exact degree, with no derivative data required from the polynomial.
The last inequality is the ordinary directional derivative at (x,y). -/
@[expose] public def Certificate (k : ℕ) (A b : ℝ) : Prop :=
  0 < k ∧ ∃ u : Slices,
  (∀ j ≤ k, Binary j (u j)) ∧ value k u 0 0 = 0 ∧
  (∃ x y, u k x y ≠ 0) ∧
  ∀ x y, 0 < x^2+y^2 → 0 < value k u x y ∧
    deriv (fun t => value k u (x+t*fx A b x y) (y+t*fy A b x y)) 0 < 0

variable {i j : ℕ} {u v w : ℝ → ℝ → ℝ} {A b : ℝ}
private theorem product (a : Binary i u) (b : Binary j w) :
    Binary (i+j) (fun x y => u x y*w x y) := by
  induction a with
  | zero => simp only [zero_mul]; exact .zero _
  | add _ _ h g => simp only [add_mul]; exact .add h g
  | term c i k =>
    induction b with
    | zero => simp only [mul_zero]; exact .zero _
    | add _ _ h g => simp only [mul_add]; exact .add h g
    | term d j l =>
      rw [show i+k+(j+l) = i+j+(k+l) by omega]
      convert Binary.term (c*d) (i+j) (k+l) using 1
      funext x y; simp only [pow_add]; ring

public theorem plain (a : Form i u v) : Binary i u := by
  induction a with
  | zero => exact .zero _
  | const c => simpa using Binary.term c 0 0
  | X => simpa using Binary.term 1 1 0
  | Y => simpa using Binary.term 1 0 1
  | add _ _ h g => exact .add h g
  | mul _ _ h g => exact product h g

private theorem powers (a : Form 1 u v) (i : ℕ) :
    ∃ w, Form i (fun x y => (u x y)^i) w := by
  induction i with
  | zero => exact ⟨_,by simpa using Form.const 1⟩
  | succ i h =>
    obtain ⟨w,f⟩ := h
    simp only [pow_succ]; exact ⟨_,f.mul a⟩

public theorem liftBinary (a : Binary i u) : ∃ v, Form i u v := by
  induction a with
  | zero => exact ⟨_,Form.zero _⟩
  | add _ _ h g => exact ⟨_,h.choose_spec.add g.choose_spec⟩
  | term c i j =>
    have f := (Form.const c).mul (powers Form.X i).choose_spec
    rw [zero_add] at f
    exact ⟨_,f.mul (powers Form.Y j).choose_spec⟩

private theorem smooth (h : Form i u v) (x y a b : ℝ) :
    Differentiable ℝ (fun t => u (x+t*a) (y+t*b)) := by
  induction h with
  | zero => exact differentiable_const _
  | const => exact differentiable_const _
  | X => exact fun t => ((((hasDerivAt_id' t).mul_const _).const_add _).differentiableAt)
  | Y => exact fun t => ((((hasDerivAt_id' t).mul_const _).const_add _).differentiableAt)
  | add _ _ f g => exact f.add g
  | mul _ _ f g => exact f.mul g

public theorem certificate_iff : Certificate i A b ↔ Cartesian i A b := by
  classical
  constructor
  · rintro ⟨hp,U,h,z,t,f⟩
    let V : Slices := fun j => if hj : j ≤ i then (liftBinary (h j hj)).choose else fun _ _ => 0
    have g (j : ℕ) (hj : j ≤ i) : Form j (U j) (V j) := by
      simp only [V,dite_eq_left hj]; exact (liftBinary (h j hj)).choose_spec
    refine ⟨hp,U,V,g,z,t,?_⟩
    intro x y l
    have d : Differentiable ℝ
        (fun s => value i U (x+s*fx A b x y) (y+s*fy A b x y)) := by
      unfold value
      exact Differentiable.fun_sum (fun j hj => smooth (g j (by have := mem_range.mp hj; omega)) _ _ _ _)
    exact ⟨(f x y l).1,_,(f x y l).2,(d 0).hasDerivAt⟩
  · rintro ⟨hp,U,V,h,z,t,f⟩
    refine ⟨hp,U,fun j l => plain (h j l),z,t,?_⟩
    intro x y l
    obtain ⟨pos,d,neg,e⟩ := f x y l
    exact ⟨pos,by rw [e.deriv]; exact neg⟩

/-- Uniform two-sided law for the least total degree of a strict polynomial
Lyapunov function for this rotating cubic. -/
public theorem minimum_polynomial_degree (B : ℝ) (hB : 1 ≤ B) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ b : ℝ, 1 ≤ b → b ≤ B →
      ∃ m w : ℝ, Params b m w ∧
      ∀ A : ℝ, let d := (A-b*w)/b
               0 < d → d ≤ 1 →
                ∃ D : ℕ, Certificate D A b ∧ (∀ j, Certificate j A b → D ≤ j) ∧
                  lo*(d^2+m^3) ≤ d^10*(D:ℝ)^8 ∧
                  d^10*(D:ℝ)^8 ≤ hi*(d^2+m^3) := by
  obtain ⟨lo,hi,lp,hp,f⟩ := physical_law B hB
  refine ⟨lo,hi,lp,hp,?_⟩
  intro b hb hu
  obtain ⟨m,w,p⟩ := paramsExist hb
  refine ⟨m,w,p,?_⟩
  intro A d hd du
  obtain ⟨D,s,min,l,u⟩ := f b m w A hb hu p hd du
  exact ⟨D,certificate_iff.mpr s,fun j h => min j (certificate_iff.mp h),l,u⟩

end
end Cubic
