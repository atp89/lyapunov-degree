module

public import RationalWindow
public import TargetDegree

@[expose] public section

open Real Collision DegreeLaw DegreeLaw.Tail Balanced
open scoped ComplexConjugate
set_option maxHeartbeats 600000
noncomputable section
namespace OneWindow
variable {m : ℕ} {g : Geometry (Fin m)} {n : ℕ} {d r C c T ε : ℝ} {a b : ℕ → ℂ}
def budget (m : ℕ) (C c T ε : ℝ) := fee C c T ε * ((m:ℝ)*2)
def R0 (r : ℝ) (_ : Fin 1) := r
def U0 (a : ℕ → ℂ) (_ : Fin 1) := a
def U1 (b : ℕ → ℂ) (_ _ : Fin 1) := b
def J (l : ℝ) (_ : Fin 1) := l

theorem derivative (v W f : ℝ → ℂ) (t : ℝ) (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ W) (hf : Differentiable ℝ f) (uv : ‖v t‖ = 1) :
    let u := fun y => part (v y) (W y*f y)
    DifferentiableAt ℝ u t ∧ deriv u t ≤
      2*((‖deriv v t‖*‖W t‖ + ‖deriv W t‖)*‖f t‖+‖W t‖*‖deriv f t‖) := by
  intro u
  have a : HasDerivAt (fun y => conj (v y)) (conj (deriv v t)) t := (hv t).hasDerivAt.star
  have b := a.mul ((hw t).hasDerivAt.mul (hf t).hasDerivAt)
  have e := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t b).const_mul (2:ℝ)
  let z := conj (deriv v t)*(W t*f t)+conj (v t)*(deriv W t*f t+W t*deriv f t)
  have h : HasDerivAt u (2*z.re) t := e
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold z
  have s := norm_add_le (conj (deriv v t)*(W t*f t)) (conj (v t)*(deriv W t*f t+W t*deriv f t))
  simp only [norm_mul,Complex.norm_conj,uv,one_mul] at s
  have q := norm_add_le (deriv W t*f t) (W t*deriv f t)
  rw [norm_mul,norm_mul] at q
  linarith only [s,q]

structure Evidence (g : Geometry (Fin m)) (G : ℝ → ℝ) (n : ℕ) (d r C c T ε : ℝ)
    (a b : ℕ → ℂ) where
  seed : Packet g r C c T ε a
  pair : Packet g r C c T ε b
  small : budget m C c T ε ≤ 1/8
  price : ℝ
  V : ℝ → ℝ
  Q : ℝ → ℝ
  v : ℝ → ℂ
  W : ℝ → ℂ
  Z : ℝ → ℂ
  unit : ∀ t, ‖v t‖ = 1
  pos : ∀ t, 0 < Q t
  vn : ∀ t, 0 ≤ V t
  der : ∀ t, HasDerivAt Q (2*(price-n*d-V t-n*G t)*Q t) t
  factor : ∀ t, Z t * v t = diskArg t ^ n * Q t
  an : AnalyticTrace Z
  split : Split v (fun _ : Fin 1 => W) (fun _ _ => 1) (U0 a) (U1 b)
  dv : Differentiable ℝ v
  dw : Differentiable ℝ W
  tiny : ∀ t, 4*budget m C c T ε*‖W t‖ ≤ 1/2
  localRate : ℝ → ℝ
  slope : ∀ (R : Rows (R0 r) (J (budget m C c T ε)) (U0 a) (U1 b)) x, R.next x=x →
    (∀ i, ‖x i‖ ≤ 2*budget m C c T ε) → ∀ t, ‖deriv (eval r (x 0)) t‖ ≤ localRate t
  pay : ∀ t, 2*((‖deriv v t‖*‖W t‖ + ‖deriv W t‖)*(2*budget m C c T ε) +
      ‖W t‖*localRate t) ≤ V t

variable {G : ℝ → ℝ}
theorem certificate (u : Evidence g G n d r C c T ε a b) (hd : u.price < n*d) :
    Hom G (2*n) true := by
  let l := budget m C c T ε
  have small : fee C c T ε * (Fintype.card (Fin m) * 2) ≤ 1/2 := by
    rw [Fintype.card_fin]
    exact u.small.trans (by norm_num)
  have fx := scalar_fixed g u.seed u.pair small
  rw [Fintype.card_fin] at fx
  obtain ⟨R,x,eq,bound,_⟩ := fx
  let f := eval r (x 0)
  have hf (t) : ‖f t‖ ≤ 2*l := (evalD u.seed.pr (x 0) t).1.trans (bound 0)
  have fd : Differentiable ℝ f := by
    intro t
    obtain ⟨z,h,_⟩ := (evalD u.seed.pr (x 0) t).2
    exact h.differentiableAt
  let q := fun t => 1+part (u.v t) (u.W t*f t)
  have pq (t) : 1/2 ≤ q t := by
    have bd : |part (u.v t) (u.W t*f t)| ≤ 1/2 := by
      unfold part
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [norm_mul,Complex.norm_conj,u.unit,one_mul,norm_mul]
      change 2*(‖u.W t‖*‖f t‖) ≤ 1/2
      have pay : 4*l*‖u.W t‖ ≤ 1/2 := u.tiny _
      linarith only [pay,mul_le_mul_of_nonneg_left (hf t) (norm_nonneg (u.W t))]
    unfold q
    linarith [(abs_le.mp bd).1]
  have sl : Slice (2*n) (fun t => u.Q t*q t) := by
    have res := cancel R u.split x 0
    rw [eq] at res
    have e : AnalyticTrace (fun t => u.v t+u.v t^2*conj (u.W t*f t)+u.W t*f t) := by
      simpa [f,Fin.sum_univ_one] using res
    apply synthesis
    convert u.an.mul e using 1
    funext t
    unfold q
    rw [Complex.ofReal_mul,←mul_assoc,←u.factor,mul_assoc,Complex.ofReal_add,Complex.ofReal_one,
      mul_add,mul_one,part_identity _ _ (u.unit t)]
    ring
  refine ⟨_,sl,fun t => mul_pos (u.pos t) (by linarith [pq t]),?_⟩
  intro t
  let v := fun t => part (u.v t) (u.W t*f t)
  obtain ⟨dv,sp⟩ := derivative u.v u.W f t u.dv u.dw fd (u.unit t)
  have dq : HasDerivAt q (deriv v t) t := dv.hasDerivAt.const_add 1
  have le : deriv v t ≤ u.V t := by
    apply sp.trans
    apply le_trans _ (u.pay t)
    have der : ‖deriv f t‖ ≤ u.localRate t := u.slope R x eq bound t
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hf t) (by positivity))
      (mul_le_mul_of_nonneg_left der (norm_nonneg _))) (by norm_num)
  have under : deriv v t ≤ 2*u.V t*q t := by nlinarith [u.vn t,pq t]
  change ((2*n:ℕ):ℝ)*G t*(u.Q t*q t) + deriv (u.Q * q) t < 0
  rw [((u.der t).mul dq).deriv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left under (u.pos t).le,
    mul_pos (sub_pos.mpr hd) (mul_pos (u.pos t) (show 0 < q t by linarith [pq t]))]
end OneWindow
