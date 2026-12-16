module
public import Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Cartesian field with radial damping A and anisotropy b. -/
@[expose] public def fx (A b x y : ℝ) :=
  (b*(x^2-y^2)-A*(x^2+y^2))*x - (x^2+y^2)*y
@[expose] public def fy (A b x y : ℝ) :=
  (b*(x^2-y^2)-A*(x^2+y^2))*y + (x^2+y^2)*x

public abbrev Slices := ℕ → ℝ → ℝ → ℝ
@[expose] public def value (k : ℕ) (u : Slices) (x y : ℝ) :=
  ∑ j ∈ range (k+1), u j x y

/-- On each line through a nonzero state in the direction of the field,
the derivative of the polynomial at the state must be strictly negative. -/
@[expose] public def Cartesian (k : ℕ) (A b : ℝ) : Prop :=
  0 < k ∧ ∃ u v : Slices,
  (∀ j ≤ k, Form j (u j) (v j)) ∧ value k u 0 0 = 0 ∧
  (∃ x y, u k x y ≠ 0) ∧
  ∀ x y, 0 < x^2+y^2 → 0 < value k u x y ∧
    ∃ d : ℝ, d < 0 ∧ HasDerivAt
      (fun t => value k u (x+t*fx A b x y) (y+t*fy A b x y)) d 0

variable {k : ℕ} {u v : ℝ → ℝ → ℝ} {x y r b z : ℝ}
public theorem hom (h : Form k u v) (r x y : ℝ) : u (r*x) (r*y) = r^k*u x y := by
  induction h with
  | zero => simp
  | const => simp
  | X => simp
  | Y => simp
  | add _ _ a b => simp only [a,b,mul_add]
  | mul _ _ a b => simp only [a,b,pow_add]; ring

private theorem directional (h : Form k u v) (x y r B T : ℝ) :
    HasDerivAt (fun t => u (r*x+t*(r*(B*x-T*y))) (r*y+t*(r*(B*y+T*x))))
      (r^k*((k:ℝ)*B*u x y+T*v x y)) 0 := by
  induction h with
  | zero => simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  | const c => simpa using hasDerivAt_const (0:ℝ) c
  | X =>
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (r*(B*x-T*y))).const_add (r*x)) using 1
    push_cast; ring
  | Y =>
    convert (((hasDerivAt_id' (0:ℝ)).mul_const (r*(B*y+T*x))).const_add (r*y)) using 1
    push_cast; ring
  | add _ _ a b => convert a.add b using 1; ring
  | mul f g a b =>
    convert a.mul b using 1
    simp only [zero_mul,add_zero,hom f,hom g,pow_add,Nat.cast_add]; ring

private theorem single (h : Form k u v) (hc : x^2+y^2=1) (hb : 0 < b) (r z : ℝ) :
    HasDerivAt (fun t => u (r*x+t*fx (b*z) b (r*x) (r*y))
      (r*y+t*fy (b*z) b (r*x) (r*y))) (b*r^2*(r^k*J k (2/b) z u v x y)) 0 := by
  have eq : (r*x)^2+(r*y)^2 = r^2 := by linear_combination r^2*hc
  have ex : fx (b*z) b (r*x) (r*y) = r*((b*r^2*(x^2-y^2-z))*x-r^2*y) := by
    rw [fx,eq]; ring
  have ey : fy (b*z) b (r*x) (r*y) = r*((b*r^2*(x^2-y^2-z))*y+r^2*x) := by
    rw [fy,eq]; ring
  simp only [ex,ey]
  convert directional h x y r (b*r^2*(x^2-y^2-z)) (r^2) using 1
  unfold J; field_simp

variable {U V : Slices}
private theorem atRay (h : ∀ j ≤ k, Form j (U j) (V j)) (hc : x^2+y^2=1)
    (hb : 0 < b) (r z : ℝ) :
    HasDerivAt (fun t => value k U (r*x+t*fx (b*z) b (r*x) (r*y))
      (r*y+t*fy (b*z) b (r*x) (r*y)))
      (b*r^2*∑ j ∈ range (k+1), r^j*J j (2/b) z (U j) (V j) x y) 0 := by
  rw [mul_sum]
  exact HasDerivAt.fun_sum (A:=fun j t => U j (r*x+t*fx (b*z) b (r*x) (r*y))
      (r*y+t*fy (b*z) b (r*x) (r*y))) (fun j hj =>
        single (h j (by have := mem_range.mp hj; omega)) hc hb r z)

private theorem valRay (h : ∀ j ≤ k, Form j (U j) (V j)) (r x y : ℝ) :
    value k U (r*x) (r*y) = ∑ j ∈ range (k+1), r^j*U j x y :=
  sum_congr rfl fun j hj => hom (h j (by have := mem_range.mp hj; omega)) r x y

private theorem valZero (h : ∀ j ≤ k, Form j (U j) (V j)) (x y : ℝ) :
    value k U 0 0 = U 0 x y := by
  have f := valRay h 0 x y
  rw [sum_range_succ'] at f
  simpa using f

private theorem polar (h : 0 < x^2+y^2) :
    ∃ r a c : ℝ, 0 < r ∧ a^2+c^2=1 ∧ x = r*a ∧ y = r*c := by
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 < r := Real.sqrt_pos_of_pos h
  have e : r^2 = x^2+y^2 := Real.sq_sqrt h.le
  exact ⟨r,x/r,y/r,hr,by rw [div_pow,div_pow,←add_div,←e,div_self (by positivity)],
    by field_simp,by field_simp⟩

public theorem cartesian_iff (k : ℕ) (z : ℝ) (hb : 0 < b) :
    Cartesian k (b*z) b ↔ Strict k (2/b) z := by
  constructor
  · rintro ⟨hk,U,V,h,zero,⟨a,c,ne⟩,cert⟩
    refine ⟨hk,U,V,h,fun x y => (valZero h x y).symm.trans zero,?_,?_⟩
    · have hp : 0 < a^2+c^2 := by
        by_contra! no
        have ha : a = 0 := by nlinarith [sq_nonneg c]
        have hc : c = 0 := by nlinarith [sq_nonneg a]
        have q := hom (h k le_rfl) 0 a c
        simp [hk.ne',ha,hc] at q
        exact ne (by rw [ha,hc,q])
      obtain ⟨r,x,y,_,cir,rfl,rfl⟩ := polar hp
      exact ⟨x,y,cir,fun u => ne (by rw [hom (h k le_rfl),u,mul_zero])⟩
    intro x y cir r hr
    have e : (r*x)^2+(r*y)^2 = r^2 := by linear_combination r^2*cir
    obtain ⟨pos,d,neg,f⟩ := cert (r*x) (r*y) (by rw [e]; positivity)
    rw [valRay h] at pos
    rw [f.unique (atRay h cir hb r z)] at neg
    exact ⟨pos,neg_of_mul_neg_right neg (by positivity)⟩
  · rintro ⟨hk,U,V,h,zero,⟨a,c,_,ne⟩,cert⟩
    refine ⟨hk,U,V,h,(valZero h a c).trans (zero a c),⟨a,c,ne⟩,?_⟩
    intro X Y p
    obtain ⟨r,x,y,hr,cir,rfl,rfl⟩ := polar p
    rw [valRay h]
    exact ⟨(cert x y cir r hr).1,_,mul_neg_of_pos_of_neg (by positivity)
      (cert x y cir r hr).2,atRay h cir hb r z⟩

end
end Cubic
