module
public import Forms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section
open Real

public theorem unitParam {x y : ℝ} (h : x^2+y^2=1) :
    ∃ t : ℝ, cos t = x ∧ sin t = y := by
  let u : ℂ := ⟨x,y⟩
  have hn : ‖u‖ = 1 := by
    have q := Complex.sq_norm u
    rw [Complex.normSq_apply] at q
    change ‖u‖^2 = x*x + y*y at q
    nlinarith [norm_nonneg u]
  refine ⟨u.arg,?_,?_⟩
  · have a := Complex.norm_mul_cos_arg u
    rw [hn,one_mul] at a
    exact a
  · have a := Complex.norm_mul_sin_arg u
    rw [hn,one_mul] at a
    exact a

public theorem angular {k : ℕ} {u v : ℝ → ℝ → ℝ} (f : Form k u v) (t : ℝ) :
    HasDerivAt (fun s => u (cos s) (sin s)) (v (cos t) (sin t)) t := by
  induction f with
  | zero => exact hasDerivAt_const _ _
  | const => exact hasDerivAt_const _ _
  | X => exact hasDerivAt_cos t
  | Y => exact hasDerivAt_sin t
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

@[expose] public def traceFn (u : ℝ → ℝ → ℝ) (s : ℝ) := u (cos s) (sin s)
@[expose] public def res (k : ℕ) (C z : ℝ) (u v : ℝ → ℝ → ℝ) (s : ℝ) :=
  - J k C z u v (cos s) (sin s)

private def expo (k : ℕ) (C z t : ℝ) :=
  (2*k/C)*(sin t*cos t-z*t)
private def weightedFn (k : ℕ) (C z : ℝ) (u : ℝ → ℝ → ℝ) (s : ℝ) :=
  exp (expo k C z s) * traceFn u s

private theorem wder {k : ℕ} {C z : ℝ} {u v : ℝ → ℝ → ℝ} (f : Form k u v)
    (hc : 0 < C) (t : ℝ) :
    HasDerivAt (weightedFn k C z u)
      (-(2/C) * exp (expo k C z t) * res k C z u v t) t := by
  have hz : HasDerivAt (fun t : ℝ => z*t) z t := by simpa using (hasDerivAt_id' t).const_mul z
  have h := ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).sub hz).const_mul (2*k/C)).exp
  unfold weightedFn traceFn
  convert h.mul (angular f t) using 1
  · rfl
  unfold res J expo
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

private theorem weightDrop (k : ℕ) (C z t : ℝ) (hk : 0 < k) (hc : 0 < C) (hz : 0 < z) :
    exp (expo k C z (t+2*π)) < exp (expo k C z t) := by
  rw [exp_lt_exp]
  unfold expo
  rw [sin_add_two_pi,cos_add_two_pi]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith only [mul_pos hz pi_pos]

public theorem sign_criterion {k : ℕ} {C z : ℝ} {u v : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hc : 0 < C) (hz : 0 < z) (f : Form k u v)
    (h : ∀ t, 0 ≤ res k C z u v t) :
    (∃ t, 0 < res k C z u v t) ↔ (∀ t, 0 < traceFn u t) := by
  let W := weightedFn k C z u
  have wd := wder (z:=z) f hc
  have di : Differentiable ℝ W := fun s => (wd s).differentiableAt
  have mono : Antitone W := antitone_of_deriv_nonpos di (by
    intro s
    rw [(wd s).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (exp_pos _).le) (h s))
  have later (t : ℝ) : W (t+2*π) = exp (expo k C z (t+2*π)) * traceFn u t := by
    simp [W,weightedFn,traceFn]
  have nn (t : ℝ) : 0 ≤ traceFn u t := by
    have q := mono (show t ≤ t+2*π by linarith [pi_pos])
    rw [later] at q
    change _ ≤ exp (expo k C z t) * traceFn u t at q
    by_contra! neg
    exact (not_lt_of_ge q) (mul_lt_mul_of_neg_right (weightDrop k C z t hk hc hz) neg)
  constructor
  · rintro ⟨s,hs⟩ t
    have pos : 0 < W s := by
      by_contra! bad
      have zero : W s = 0 := le_antisymm bad (mul_nonneg (exp_pos _).le (nn s))
      have minW : IsLocalMin W s :=
        (show IsMinOn W Set.univ s from fun x _ => zero.le.trans (mul_nonneg (exp_pos _).le (nn x))).isLocalMin
          (by simp)
      have q := minW.hasDerivAt_eq_zero (wd s)
      exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (exp_pos _).ne') hs.ne') q
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/(2*π))
    have big := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
    have ps : 0 < traceFn u s := pos_of_mul_pos_right pos (exp_pos _).le
    have pp : 0 < W (s+n*(2*π)) := by
      unfold W weightedFn
      apply mul_pos (exp_pos _)
      simpa only [traceFn,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi] using ps
    exact pos_of_mul_pos_right (pp.trans_le (mono (by linarith : t ≤ s+n*(2*π)))) (exp_pos _).le
  · intro hn
    by_contra! no
    have up : Monotone W := monotone_of_deriv_nonneg di (by
      intro s
      rw [(wd s).deriv,le_antisymm (no s) (h s),mul_zero])
    have q := up (show (0:ℝ) ≤ 0+2*π by linarith [pi_pos])
    rw [later] at q
    exact (not_lt_of_ge q) (mul_lt_mul_of_pos_right (weightDrop k C z 0 hk hc hz) (hn 0))


@[expose] public def HasResidual (k : ℕ) (C z : ℝ) :=
  ∃ u v, Form k u v ∧ (∀ t, 0 ≤ res k C z u v t) ∧ ∃ t, 0 < res k C z u v t

public theorem weak_to_res {k : ℕ} {C z : ℝ} (hk : 0 < k) (hc : 0 < C) (hz : 0 < z)
    (w : Weak k C z) : HasResidual k C z := by
  obtain ⟨u,v,f,⟨x,y,c,p⟩,h⟩ := w
  have pos (t : ℝ) : 0 ≤ res k C z u v t :=
    neg_nonneg.mpr (h _ _ (cos_sq_add_sin_sq t)).2
  refine ⟨u,v,f,pos,?_⟩
  obtain ⟨s,rfl,rfl⟩ := unitParam c
  by_contra! no
  have wd := wder (z:=z) f hc
  have up : Monotone (weightedFn k C z u) := monotone_of_deriv_nonneg
    (fun s => (wd s).differentiableAt) (by
      intro t; rw [(wd t).deriv,le_antisymm (no t) (pos t),mul_zero])
  have q := up (show s ≤ s+2*π by linarith [pi_pos])
  simp only [weightedFn,traceFn,cos_add_two_pi,sin_add_two_pi] at q
  exact (not_lt_of_ge q) (mul_lt_mul_of_pos_right (weightDrop k C z s hk hc hz) p)

public theorem res_to_pos {k : ℕ} {C z : ℝ} (hk : 0 < k) (hc : 0 < C) (hz : 0 < z)
    (r : HasResidual k C z) : PositiveWeak k C z := by
  obtain ⟨u,v,f,h,yes⟩ := r
  refine ⟨u,v,f,?_⟩
  intro x y cir
  obtain ⟨t,rfl,rfl⟩ := unitParam cir
  exact ⟨(sign_criterion hk hc hz f h).mp yes t,neg_nonneg.mp (h t)⟩

public theorem sign_equiv {k : ℕ} {C z : ℝ} (hk : 0 < k) (hc : 0 < C) (hz : 0 < z) :
    Weak k C z ↔ PositiveWeak k C z := by
  refine ⟨fun h => res_to_pos hk hc hz (weak_to_res hk hc hz h),?_⟩
  rintro ⟨u,v,f,h⟩
  exact ⟨u,v,f,⟨1,0,by norm_num,(h 1 0 (by norm_num)).1⟩,
    fun x y c => ⟨(h x y c).1.le,(h x y c).2⟩⟩
end
end Cubic

