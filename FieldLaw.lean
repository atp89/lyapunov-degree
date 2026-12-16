module

public import Merger

@[expose] public section

open Real Collision Cubic Finset
noncomputable section
namespace DegreeLaw
abbrev FieldFn := ℝ → ℝ → ℝ
def Rotates (F H : FieldFn) (G : ℝ → ℝ) : Prop :=
  ∀ t r : ℝ, 0 < r → ∃ w : ℝ, 0 < w ∧
    F (r*cos t) (r*sin t) = r*(w*G t*cos t - w*sin t) ∧
    H (r*cos t) (r*sin t) = r*(w*G t*sin t + w*cos t)
def PolynomialCert (F H : FieldFn) (k : ℕ) : Prop :=
  0 < k ∧ ∃ u : Slices, (∀ j ≤ k, Binary j (u j)) ∧ value k u 0 0 = 0 ∧
  (∃ x y, u k x y ≠ 0) ∧
  ∀ x y, 0 < x^2+y^2 → 0 < value k u x y ∧
    deriv (fun s => value k u (x+s*F x y) (y+s*H x y)) 0 < 0

variable {F H : FieldFn} {G : ℝ → ℝ} {k : ℕ} {u v : FieldFn} {x y : ℝ}
variable {U V : Slices}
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

def traceOf (U : Slices) (j : ℕ) (t : ℝ) := U j (cos t) (sin t)
private theorem ray (rot : Rotates F H G) (h : ∀ j ≤ k, Form j (U j) (V j)) (t r : ℝ)
    (hr : 0 < r) :
    (0 < value k U (r*cos t) (r*sin t) ∧
      deriv (fun s => value k U (r*cos t+s*F (r*cos t) (r*sin t))
        (r*sin t+s*H (r*cos t) (r*sin t))) 0 < 0) ↔
    (0 < ∑ j ∈ range (k+1), r^j * traceOf U j t ∧
      (∑ j ∈ range (k+1), r^j * Collision.drift G j (traceOf U j) t) < 0) := by
  obtain ⟨w,pw,a,b⟩ := rot t r hr
  rw [a,b,valRay h]
  apply and_congr_right
  intro _
  have aux (j : ℕ) (hj : j ∈ range (k+1)) :
      HasDerivAt (fun s => U j (r*cos t+s*(r*(w*G t*cos t-w*sin t)))
        (r*sin t+s*(r*(w*G t*sin t+w*cos t))))
        (w*(r^j*Collision.drift G j (traceOf U j) t)) 0 := by
    have e := h j (by have := mem_range.mp hj;omega)
    convert directional e (cos t) (sin t) r (w*G t) w using 1
    unfold Collision.drift traceOf
    rw [(Cubic.angular e t).deriv];ring
  have der := HasDerivAt.fun_sum (A:=fun j s => U j
    (r*cos t+s*(r*(w*G t*cos t-w*sin t))) (r*sin t+s*(r*(w*G t*sin t+w*cos t)))) aux
  unfold value
  rw [der.deriv,←mul_sum]
  exact ⟨fun a => neg_of_mul_neg_right a pw.le,fun a => mul_neg_of_pos_of_neg pw a⟩

theorem cartesian (rot : Rotates F H G) : PolynomialCert F H k ↔ Cert G k := by
  classical
  constructor
  · rintro ⟨hk,U,h,z,⟨a,c,ne⟩,cert⟩
    let V : Slices := fun j => if hj : j ≤ k then (liftBinary (h j hj)).choose else fun _ _ => 0
    have g (j : ℕ) (hj : j ≤ k) : Form j (U j) (V j) := by
      simp only [V,dite_eq_left hj]; exact (liftBinary (h j hj)).choose_spec
    refine ⟨hk,traceOf U,fun j hj => form_slice (g j hj),fun t =>
      (valZero g (cos t) (sin t)).symm.trans z,?_,?_⟩
    · have hp : 0 < a^2+c^2 := by
        by_contra! no
        have ha : a = 0 := by nlinarith [sq_nonneg c]
        have hc : c = 0 := by nlinarith [sq_nonneg a]
        have q := hom (g k le_rfl) 0 a c
        simp [hk.ne',ha,hc] at q
        exact ne (by rw [ha,hc,q])
      obtain ⟨r,x,y,_,cir,rfl,rfl⟩ := polar hp
      obtain ⟨t,rfl,rfl⟩ := unitParam cir
      exact ⟨t,fun u => ne (by unfold traceOf at u;rw [hom (g k le_rfl),u,mul_zero])⟩
    intro t r hr
    apply (ray rot g t r hr).mp
    apply cert
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq];positivity
  · rintro ⟨hk,f,h,z,⟨t,ne⟩,cert⟩
    have e (j : ℕ) : ∃ u v, j ≤ k → Form j u v ∧ f j = (fun s => u (cos s) (sin s)) := by
      by_cases hj : j ≤ k
      · obtain ⟨u,v,b⟩ := slice_form (h j hj)
        exact ⟨u,v,fun _ => b⟩
      exact ⟨fun _ _ => 0,fun _ _ => 0,fun q => (hj q).elim⟩
    choose U V hv using e
    have g (j) (hj : j ≤ k) := (hv j hj).1
    have eq (j) (hj : j ≤ k) : f j = traceOf U j := (hv j hj).2
    rw [eq k le_rfl] at ne
    refine ⟨hk,U,fun j hj => plain (g j hj),(valZero g (cos t) (sin t)).trans ?_,
      ⟨cos t,sin t,ne⟩,?_⟩
    · rw [eq 0 (Nat.zero_le _)] at z
      exact z t
    intro x y pos
    obtain ⟨r,a,c,hr,cir,rfl,rfl⟩ := polar pos
    obtain ⟨s,rfl,rfl⟩ := unitParam cir
    apply (ray rot g s r hr).mpr
    have q := cert s r hr
    constructor
    · convert q.1 using 1
      apply sum_congr rfl;intro j hj;rw [eq j (by have := mem_range.mp hj;omega)]
    · convert q.2 using 1
      apply sum_congr rfl;intro j hj;rw [eq j (by have := mem_range.mp hj;omega)]
end DegreeLaw
