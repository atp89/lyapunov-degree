module

public import Motion
public import Positive

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered
theorem prod_motion {m : ℕ} (a z : Fin m → ℂ) (d : Fin m → ℝ)
    {e : ℝ} (pe : 0 < e) (se : e ≤ 1) (da : ∀ i, ‖a i‖ ≤ d i^2)
    (dz : ∀ i, ‖z i - a i‖ ≤ 6*e*d i^2) (s : Finset (Fin m)) :
    ‖∏ i ∈ s, z i - ∏ i ∈ s, a i‖ ≤ 13^s.card*e*∏ i ∈ s, d i^2 := by
  induction s using Finset.induction_on with
  | empty => simp [pe.le]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ]
    have up : ‖z i‖ ≤ 7*d i^2 := by
      linarith only [norm_sub_norm_le (z i) (a i),dz i,da i,mul_le_mul_of_nonneg_right se (sq_nonneg (d i))]
    have P : ‖∏ j ∈ s, a j‖ ≤ ∏ j ∈ s, d j^2 := by
      rw [norm_prod];exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => da j)
    rw [show z i*(∏ j ∈ s, z j) - a i*(∏ j ∈ s, a j) =
      z i*((∏ j ∈ s, z j) - ∏ j ∈ s, a j) + (z i-a i)*(∏ j ∈ s, a j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have v := mul_le_mul up ih (norm_nonneg _) (by positivity)
    have w := mul_le_mul (dz i) P (norm_nonneg _) (by positivity)
    have p : 0 ≤ ∏ j ∈ s, d j^2 := prod_nonneg (fun _ _ => sq_nonneg _)
    linarith only [v,w,mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 13) (n:=s.card))
      (show 0 ≤ e*d i^2*(∏ j ∈ s, d j^2) by positivity)]
namespace Frame
variable {m : ℕ} (f : Frame m) {q g e u l a A M : ℝ}
def complexU (x : Fin m → ℝ) (Z : ℂ) (q l u : ℝ) :=
  Z*(∏ i, zB (f.b i) (x i) u) +
  (l:ℂ)*((f.t:ℂ)*∑ i, (q:ℂ)^i.val*zK (f.r i) (f.y i) u)
def loss (m : ℕ) (M l : ℝ) := M*13^m + M + l*(m*(Q*4^m))
theorem baseZ (x : Fin m → ℝ) (sx : ∀ i, f.s i = |x i|)
    (pe : 0 < e) (se : e ≤ 1) (hu : |u| ≤ 1) (small : ∀ i, |u| ≤ e*f.d i)
    (Z : ℂ) (pz : ‖Z‖ ≤ M) (pm : 0 ≤ M) (az : ‖Z-(A:ℂ)‖ ≤ M*e) :
    ‖Z*(∏ i, zB (f.b i) (x i) u) - (A:ℂ)*(f.B:ℂ)‖ ≤ (M*13^m+M)*e*f.S := by
  have da (i) : ‖(base (f.b i) (f.s i):ℂ)‖ ≤ f.d i^2 := by
    have nn : 0 ≤ base (f.b i) (f.s i) := by
      unfold base;nlinarith [f.bo i,cos_le_one (f.s i)]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
    apply (base_bounds (f.bn i) (f.bo i) (f.sn i) (f.sp i)).2.trans
    exact pow_le_pow_left₀ (add_nonneg (f.bn i) (f.sn i)) (add_le_add_left (f.br i) _) _
  have dz (i) : ‖zB (f.b i) (x i) u - (base (f.b i) (f.s i):ℂ)‖ ≤ 6*e*f.d i^2 := by
    have sm := small i
    unfold d at *
    rw [sx i] at sm ⊢
    exact bmotion (f.rp i) (f.bn i) (f.bo i) hu se sm
  have v := prod_motion _ _ _ pe se da dz univ
  rw [card_univ,Fintype.card_fin,←Complex.ofReal_prod] at v
  have p : ‖(f.B:ℂ)‖ ≤ f.S := by
    rw [B,Complex.ofReal_prod,norm_prod];exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => da j)
  let W := ∏ i, zB (f.b i) (x i) u
  change ‖W - (f.B:ℂ)‖ ≤ 13^m*e*f.S at v
  change ‖Z*W - _‖ ≤ _
  rw [show Z*W-(A:ℂ)*(f.B:ℂ) = Z*(W-(f.B:ℂ))+(Z-(A:ℂ))*(f.B:ℂ) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul pz v (norm_nonneg _) pm,mul_le_mul az p (norm_nonneg _) (by positivity)]
theorem corrZ (c : f.Cut q g) (pe : 0 < e) (se : 2*e ≤ 1) (tiny : 24*e*L ≤ 1)
    (hu : |u| ≤ 1) (small : ∀ i, |u| ≤ e*f.d i) :
    f.t*‖(∑ i, (q:ℂ)^i.val*zK (f.r i) (f.y i) u) - (f.corr q:ℂ)‖ ≤
      (m:ℝ)*(Q*4^m)*e*f.S := by
  rw [corr,Complex.ofReal_sum,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) f.pt.le).trans
  rw [mul_sum]
  have w (i : Fin m) : f.t*‖(q:ℂ)^i.val*zK (f.r i) (f.y i) u - (f.term q i:ℂ)‖ ≤
      Q*4^m*e*f.S := by
    have bd : f.d i ≤ 2*(f.r i+|f.y i|) := by
      unfold d;linarith [f.ty i,f.hr i,abs_nonneg (f.y i)]
    have v := (kmotion (f.rp i) (f.yp i) hu pe se tiny (small i) bd).2
    rw [term,Complex.ofReal_mul,Complex.ofReal_pow,←mul_sub,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos c.pq]
    apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ c.pq.le c.oq)) f.pt.le).trans
    linarith only [mul_le_mul_of_nonneg_right (f.tbound i)
      (norm_nonneg (zK (f.r i) (f.y i) u - (K (f.r i) (f.y i):ℂ))),
      mul_le_mul_of_nonneg_right v (show 0 ≤ 4^m*f.S by have := f.spos;positivity)]
  have t := sum_le_sum (s:=univ) (fun i _ => w i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  linarith only [t]
end Frame
end Ordered
