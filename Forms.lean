module
public import Pivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Cubic
open Finset
noncomputable section

/-- Homogeneous binary forms and their angular derivatives. The rules
generate monomials from x and y, with constants in degree zero. -/
public inductive Form : ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop where
  | zero (k : ℕ) : Form k (fun _ _ => 0) (fun _ _ => 0)
  | const (a : ℝ) : Form 0 (fun _ _ => a) (fun _ _ => 0)
  | X : Form 1 (fun x _ => x) (fun _ y => -y)
  | Y : Form 1 (fun _ y => y) (fun x _ => x)
  | add {j : ℕ} {u v t w : ℝ → ℝ → ℝ} : Form j u v → Form j t w →
      Form j (fun x y => u x y + t x y) (fun x y => v x y + w x y)
  | mul {j k : ℕ} {u v t w : ℝ → ℝ → ℝ} : Form j u v → Form k t w →
      Form (j+k) (fun x y => u x y * t x y) (fun x y => v x y * t x y + u x y * w x y)

/-- The normalized directional derivative at radius one. -/
@[expose] public def J (k : ℕ) (C z : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (k:ℝ)*(x^2-y^2-z)*u x y + C/2*v x y

/-- Exact degree k, written along all unit rays. A slice j contributes r^j to
the value and r^(j+2) to the directional derivative. We divide the latter by
the common positive factor r² and the normalization of time. -/
@[expose] public def Strict (k : ℕ) (C z : ℝ) : Prop :=
  0 < k ∧ ∃ u v : ℕ → ℝ → ℝ → ℝ,
  (∀ j ≤ k, Form j (u j) (v j)) ∧ (∀ x y, u 0 x y = 0) ∧
  (∃ x y, x^2+y^2 = 1 ∧ u k x y ≠ 0) ∧
  ∀ x y, x^2+y^2 = 1 → ∀ r : ℝ, 0 < r →
    0 < ∑ j ∈ range (k+1), r^j*u j x y ∧
    (∑ j ∈ range (k+1), r^j*J j C z (u j) (v j) x y) < 0

/-- A nonzero nonnegative leading slice whose derivative is nonpositive. -/
@[expose] public def Weak (k : ℕ) (C z : ℝ) : Prop :=
  ∃ u v, Form k u v ∧ (∃ x y, x^2+y^2 = 1 ∧ 0 < u x y) ∧
    ∀ x y, x^2+y^2 = 1 → 0 ≤ u x y ∧ J k C z u v x y ≤ 0

/-- A homogeneous form with positive value throughout the unit circle. -/
@[expose] public def PositiveWeak (k : ℕ) (C z : ℝ) : Prop :=
  ∃ u v, Form k u v ∧ ∀ x y, x^2+y^2 = 1 → 0 < u x y ∧ J k C z u v x y ≤ 0

private theorem leading (k : ℕ) (f : ℕ → ℝ)
    (pos : ∀ r : ℝ, 0 < r → 0 < ∑ j ∈ range (k+1), r^j*f j) :
    0 ≤ f k := by
  by_contra! h
  let S := ∑ j ∈ range k, |f j|
  have sn : 0 ≤ S := sum_nonneg (fun _ _ => abs_nonneg _)
  let r := 1 + S/(-f k)
  have rg : 1 ≤ r := le_add_of_nonneg_right (div_nonneg sn (by linarith))
  have rp : 0 < r := by linarith
  have p := pos r rp
  rw [sum_range_succ] at p
  have small (i : ℕ) (hi : i ∈ range k) : r * (r^i*f i) ≤ r^k*|f i| := by
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rg (mem_range.mp hi)) (abs_nonneg _))
  have t := sum_le_sum small
  rw [← mul_sum,← mul_sum] at t
  change _ ≤ r^k*S at t
  have q : r * f k = f k - S := by unfold r; field_simp [h.ne]; ring
  have eq : r*(r^k*f k) = r^k*(f k-S) := by rw [←q];ring
  linarith only [t,mul_pos rp p,eq,mul_neg_of_pos_of_neg (show 0 < r^k by positivity) h]

/-- Every mixed-degree certificate gives a weak form in its top degree. -/
public theorem top_form (k : ℕ) (C z : ℝ) (p : Strict k C z) : Weak k C z := by
  obtain ⟨_,u,v,forms,_,⟨a,b,c,nonzero⟩,ray⟩ := p
  have nn (x y : ℝ) (circle : x^2+y^2=1) : 0 ≤ u k x y :=
    leading k (fun j => u j x y) (fun r hr => (ray x y circle r hr).1)
  refine ⟨u k,v k,forms k le_rfl,⟨a,b,c,lt_of_le_of_ne (nn a b c) nonzero.symm⟩,?_⟩
  intro x y circle
  refine ⟨nn x y circle,?_⟩
  have h := leading k (fun j => -J j C z (u j) (v j) x y) (by
    intro r hr
    simp only [mul_neg,Finset.sum_neg_distrib,neg_pos]
    exact (ray x y circle r hr).2)
  exact neg_nonneg.mp h

private theorem parity (k : ℕ) (u v : ℝ → ℝ → ℝ) (f : Form k u v)
    (x y : ℝ) : u (-x) (-y) = (-1:ℝ)^k * u x y := by
  induction f with
  | zero => simp
  | const => simp
  | X => simp
  | Y => simp
  | add _ _ h g => dsimp only; rw [h,g]; ring
  | mul _ _ h g => dsimp only; rw [h,g,pow_add]; ring

public theorem even_degree (k : ℕ) (C z : ℝ) (p : Strict k C z) : Even k := by
  obtain ⟨u,v,f,⟨x,y,c,h⟩,b⟩ := top_form _ _ _ p
  by_contra he
  have odd := Nat.not_even_iff_odd.mp he
  have q := (b (-x) (-y) (by simpa using c)).1
  rw [parity k u v f,odd.neg_one_pow] at q
  linarith


public theorem power_form (k l : ℕ) (C z : ℝ) (p : Weak k C z) : Weak (l*k) C z := by
  obtain ⟨u,v,f,⟨a,b,c,hit⟩,good⟩ := p
  have aux : ∀ i : ℕ, ∃ t w, Form (i*k) t w ∧ 0 < t a b ∧
      ∀ x y, x^2+y^2=1 → 0 ≤ t x y ∧ J (i*k) C z t w x y ≤ 0 := by
    intro i
    induction i with
    | zero =>
      rw [zero_mul]
      exact ⟨_,_,Form.const 1,by norm_num,by intros; simp [J]⟩
    | succ i ih =>
      obtain ⟨t,w,g,ok,all⟩ := ih
      rw [Nat.succ_mul]
      refine ⟨_,_,Form.mul g f,mul_pos ok hit,?_⟩
      intro x y cir
      obtain ⟨nn,le⟩ := all x y cir
      obtain ⟨nn',le'⟩ := good x y cir
      refine ⟨mul_nonneg nn nn',?_⟩
      have m := add_nonpos (mul_nonpos_of_nonpos_of_nonneg le nn') (mul_nonpos_of_nonneg_of_nonpos nn le')
      unfold J at m ⊢
      simp only [Nat.cast_add]
      linarith only [m]
  obtain ⟨t,w,g,pos,all⟩ := aux l
  exact ⟨t,w,g,⟨a,b,c,pos⟩,all⟩

/-- Raising the damping strictly improves any everywhere positive weak form. -/
public theorem raise_damping (k : ℕ) (C z z' : ℝ) (hk : 0 < k)
    (lt : z < z') (p : PositiveWeak k C z) : Strict k C z' := by
  obtain ⟨u,v,f,good⟩ := p
  have ne : 0 ≠ k := hk.ne
  let U := fun i : ℕ => if i = k then u else fun _ _ => (0:ℝ)
  let V := fun i : ℕ => if i = k then v else fun _ _ => (0:ℝ)
  refine ⟨hk,U,V,?_,by simp [U,ne],⟨1,0,by norm_num,?_⟩,?_⟩
  · intro j _
    by_cases h : j = k
    · subst j; simpa [U,V] using f
    · simp only [U,V,ite_eq_right h]; exact Form.zero _
  · simpa [U] using (good 1 0 (by norm_num)).1.ne'
  · intro x y cir r hr
    obtain ⟨pos,der⟩ := good x y cir
    have d : J k C z' u v x y < 0 := by
      have s := mul_pos (mul_pos (show (0:ℝ) < k by exact_mod_cast hk) (sub_pos.mpr lt)) pos
      unfold J at der ⊢
      linarith only [s,der]
    constructor
    · rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
      · simpa [U] using mul_pos (pow_pos hr k) pos
      · intro j _ hj; simp [U,hj]
    · rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
      · simpa [U,V] using mul_neg_of_pos_of_neg (pow_pos hr k) d
      · intro j _ hj; simp [U,V,hj,J]

/-- The outstanding homogeneous alternative. This is a proposition,
not an axiom. It contains no degree estimates. -/
@[expose] public def Alternative (C : ℝ) : Prop :=
  ∀ (n : ℕ) (z : ℝ), 0 < n → 0 < z →
    (Weak (2*n) C z → ¬Orbit n (linearRate C n) z) ∧
    (¬Orbit n (linearRate C n) z → PositiveWeak (2*n) C z)

public theorem form_links (C w d : ℝ) (hw : 0 ≤ w) (hd : 0 < d)
    (alt : Alternative C) : Links (fun n => Strict (2*n) C (w+d)) C w d := by
  constructor
  · intro n hit
    have len : 0 < 2*n := hit.1
    have pos : 0 < n := by omega
    refine ⟨pos,(alt (40*n) (w+d) (by omega) (by linarith)).1 ?_⟩
    rw [show 2*(40*n) = 40*(2*n) by ring]
    exact power_form _ _ _ _ (top_form _ _ _ hit)
  · intro n len miss
    exact raise_damping _ _ _ _ (by omega) (by linarith) ((alt n _ (by omega) (by linarith)).2 miss)

/-- Full mixed-degree conclusion subject to the homogeneous alternative. -/
public theorem degree_of_alternative (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ (m C w d : ℝ), 0 ≤ m → 2*a ≤ 1-m → a ≤ (1-m)^3 →
      0 < C → C^2 = 4*(1-m)^3 → 0 ≤ w → w^2 = m^3 → 0 < d → d ≤ 1 →
      Alternative C →
      ∃ D : ℕ, Strict D C (w+d) ∧ (∀ j, Strict j C (w+d) → D ≤ j) ∧
        lo*(d^2+m^3) ≤ d^10*(D:ℝ)^8 ∧
        d^10*(D:ℝ)^8 ≤ hi*(d^2+m^3) := by
  obtain ⟨lo,hi,lp,hp,transfer⟩ := minimum_transfer a ha ha1
  refine ⟨lo,hi,lp,hp,?_⟩
  intro m C w d hm margin floorQ hc rel hw eq hd du alt
  obtain ⟨n,hit,mn,low,high⟩ := transfer _ m C w d hm margin floorQ hc rel hw eq hd du (form_links C w d hw hd alt)
  refine ⟨2*n,hit,?_,by push_cast; exact low,by push_cast; exact high⟩
  intro j hj
  obtain ⟨k,hk⟩ := even_degree _ _ _ hj
  rw [←two_mul] at hk
  subst j
  exact Nat.mul_le_mul_left _ (mn k hj)
end
end Cubic

