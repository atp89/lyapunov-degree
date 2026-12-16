module

public import Header
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open Real Finset
noncomputable section
namespace Collision
-- The leading-coefficient argument is reused from the prior cubic Forms.lean.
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

def Slice (j : ℕ) (u : ℝ → ℝ) : Prop :=
  (∃ c : ℕ → ℝ, ∀ t, u t = ∑ i ∈ range (j+1), c i * cos t ^ i * sin t ^ (j-i)) ∧
  Differentiable ℝ u

def drift (G : ℝ → ℝ) (j : ℕ) (u : ℝ → ℝ) (t : ℝ) :=
  j * G t * u t + deriv u t

def Cert (G : ℝ → ℝ) (D : ℕ) : Prop :=
  0 < D ∧ ∃ u : ℕ → ℝ → ℝ, (∀ j ≤ D, Slice j (u j)) ∧ (∀ t, u 0 t = 0) ∧
   (∃ t, u D t ≠ 0) ∧ ∀ t r : ℝ, 0 < r →
     0 < ∑ j ∈ range (D+1), r^j * u j t ∧
     (∑ j ∈ range (D+1), r^j * drift G j (u j) t) < 0

def Hom (G : ℝ → ℝ) (D : ℕ) (strict : Bool) : Prop :=
  ∃ p, Slice D p ∧ (∀ t, 0 < p t) ∧
   ∀ t, if strict then drift G D p t < 0 else drift G D p t ≤ 0

variable {G p : ℝ → ℝ} {D : ℕ}

theorem Slice.neg (f : Slice D p) (t : ℝ) : p (t+π) = (-1:ℝ)^D * p t := by
  obtain ⟨⟨c,h⟩,_⟩ := f
  rw [h,h,cos_add_pi,sin_add_pi, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [neg_eq_neg_one_mul,neg_eq_neg_one_mul (sin t),mul_pow,mul_pow]
  have z : (-1:ℝ)^D = (-1:ℝ)^i * (-1:ℝ)^(D-i) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [z]
  ring

theorem positive (f : Slice D p) (lo : ∃ M, ∀ t, M ≤ G t)
    (nn : ∀ t, 0 ≤ p t) (nz : ∃ t, p t ≠ 0)
    (der : ∀ t, drift G D p t ≤ 0) (t : ℝ) : 0 < p t := by
  obtain ⟨M,lb⟩ := lo
  obtain ⟨x,n⟩ := nz
  have pos := lt_of_le_of_ne (nn x) n.symm
  let a := (D:ℝ)*M
  let w := fun u => exp (a*u)*p u
  have wd (s : ℝ) : HasDerivAt w (exp (a*s)*(a*p s+deriv p s)) s := by
    have hh := (((hasDerivAt_id' s).const_mul a).exp).mul (f.2 s).hasDerivAt
    convert hh using 1; simp; ring
  have mono : Antitone w := antitone_of_deriv_nonpos (fun s => (wd s).differentiableAt) (by
    intro s
    rw [(wd s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    apply le_trans _ (der s)
    unfold drift a
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lb s) (by positivity)) (nn s)) le_rfl)
  obtain ⟨k,hk⟩ := exists_nat_gt ((t-x)/(2*π))
  have hk' : t ≤ x + k*(2*π) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have later : p (x+k*(2*π)) = p x := by
    obtain ⟨⟨c,h⟩,_⟩ := f
    rw [h,h,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi]
  have e := mono hk'
  unfold w at e
  rw [later] at e
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) pos).trans_le e) (exp_pos _).le

theorem leading_form (lower : ∃ M, ∀ t, M ≤ G t) (p : Cert G D) :
    ∃ n : ℕ, 0 < n ∧ D=2*n ∧ Hom G (2*n) false := by
  obtain ⟨hd,u,f,_,nz,c⟩ := p
  have nn (t : ℝ) := leading D (fun j => u j t) (fun r hr => (c t r hr).1)
  have der (t : ℝ) : drift G D (u D) t ≤ 0 := by
    apply neg_nonneg.mp
    apply leading D (fun j => -drift G j (u j) t)
    intro r hr
    simp only [mul_neg,Finset.sum_neg_distrib,neg_pos]
    exact (c t r hr).2
  have pos := positive (f _ le_rfl) lower nn nz der
  have ev : Even D := by
    by_contra h
    have q := (f D le_rfl).neg 0
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow] at q
    linarith [pos (0+π),pos 0]
  obtain ⟨n,e⟩ := ev
  have eq : D=2*n := by omega
  refine ⟨n,by omega,eq,?_⟩
  rw [←eq]
  exact ⟨u D,f _ le_rfl,pos,fun t => by simpa using der t⟩

theorem homogeneous (hd : 0 < D) (p : Hom G D true) : Cert G D := by
  obtain ⟨p,f,pos,d⟩ := p
  let u := fun j : ℕ => if j=D then p else fun _ : ℝ => (0:ℝ)
  refine ⟨hd,u,?_,by simp [u,hd.ne],⟨0,by simpa [u] using (pos 0).ne'⟩,?_⟩
  · intro j _
    by_cases h : j=D
    · subst j; simpa [u] using f
    · simp only [u,ite_eq_right h]
      exact ⟨⟨fun _ => 0,by simp⟩,differentiable_const _⟩
  intro t r hr
  constructor
  · rw [sum_eq_single_of_mem D (mem_range.mpr (by omega))]
    · simpa [u] using mul_pos (pow_pos hr D) (pos t)
    · intro j _ h; simp [u,h]
  · rw [sum_eq_single_of_mem D (mem_range.mpr (by omega))]
    · have h : drift G D p t < 0 := by simpa using d t
      simpa [u] using mul_neg_of_pos_of_neg (pow_pos hr D) h
    · intro j _ h; simp [u,h,drift]
end Collision
