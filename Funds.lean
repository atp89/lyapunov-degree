module

public import TailCancel
public import Angular

@[expose] public section

open Collision Real Metric Finset
noncomputable section
namespace DegreeLaw
structure Funds (m : ℕ) where
  A : ℝ
  H : ℝ
  l : ℝ
  γ : ℝ
  K : ℝ
  M : ℝ
  ap : 0 ≤ A
  hp : 0 ≤ H
  lp : 0 < l
  gp : 0 < γ
  kp : 1 ≤ K
  mp : 0 ≤ M
  small : 8*m*A ≤ K
  pay : 2*H*A ≤ l*K
theorem funding (m : ℕ) (A H l γ M : ℝ) (ap : 0 ≤ A) (hp : 0 ≤ H) (lp : 0 < l)
    (gp : 0 < γ) (mp : 0 ≤ M) :
    ∃ B : Funds m, B.A=A ∧ B.H=H ∧ B.l=l ∧ B.γ=γ ∧ B.M=M := by
  let K := max 1 (max (8*m*A) (2*H*A/l))
  have s : 8*m*A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have d : 2*H*A/l ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨⟨A,H,l,γ,K,M,ap,hp,lp,gp,le_max_left _ _,mp,s,by
    rw [mul_comm l];exact (div_le_iff₀ lp).mp d⟩,rfl,rfl,rfl,rfl,rfl⟩
variable {m : ℕ}
namespace Funds
variable (B : Funds m)
def η (T μ : ℝ) := B.A * exp (-(B.γ*T))/μ^(2*m+2)
def spend (T : ℝ) := B.K * exp (-(B.γ*(T-B.K)))
theorem pos : 0 < B.K := zero_lt_one.trans_le B.kp
theorem positive {T μ : ℝ} (h : 1 ≤ μ) : 0 ≤ B.η T μ :=
  div_nonneg (mul_nonneg B.ap (exp_pos _).le) (pow_nonneg (zero_le_one.trans h) _)
theorem small_one {T μ : ℝ} (ht : B.K ≤ T) (hm : T ≤ μ) : m*B.η T μ ≤ 1/8 := by
  have pm : 1 ≤ μ := B.kp.trans (ht.trans hm)
  have v := B.pos.trans_le ht
  have u : exp (-(B.γ*T)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos B.gp v).le)
  have a : μ ≤ μ^(2*m+2) := by
    simpa using pow_le_pow_right₀ pm (show 1 ≤ 2*m+2 by omega)
  rw [η,←mul_div_assoc,div_le_iff₀ (pow_pos (zero_lt_one.trans_le pm) _)]
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (Nat.cast_nonneg m) B.ap),
    B.small,ht,hm,a]
theorem total {T : ℝ} (μ : Fin m → ℝ) (many : 0 < m)
    (ht : B.K ≤ T) (hm : ∀ i, T ≤ μ i) : ∑ i, 4*B.η T (μ i) ≤ 1/2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => B.small_one ht (hm i))
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [←mul_sum]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast many)
  linarith only [h]
theorem settle {T μ z v : ℝ} (ht : B.K ≤ T) (hm : T ≤ μ) (pz : 0 ≤ z)
    (speed : v ≤ B.H*μ*z) : 2*B.η T μ*v ≤ B.l*B.spend T*z := by
  have pm := B.kp.trans (ht.trans hm)
  have p := zero_lt_one.trans_le pm
  have u : B.η T μ * μ ≤ B.A*exp (-(B.γ*T)) := by
    rw [η,pow_succ]
    have eq : B.A*exp (-(B.γ*T))/(μ^(2*m+1)*μ)*μ =
        B.A*exp (-(B.γ*T))/μ^(2*m+1) := by field_simp
    rw [eq]
    exact div_le_self (mul_nonneg B.ap (exp_pos _).le) (one_le_pow₀ pm)
  have a : exp (-(B.γ*T)) ≤ exp (-(B.γ*(T-B.K))) := by
    rw [exp_le_exp];nlinarith [mul_pos B.gp B.pos]
  have b := mul_le_mul B.pay a (exp_pos _).le (mul_pos B.lp B.pos).le
  apply (mul_le_mul_of_nonneg_left speed (mul_nonneg (by norm_num) (B.positive pm))).trans
  unfold spend
  linarith only [mul_le_mul_of_nonneg_right b pz,
    mul_le_mul_of_nonneg_right u (mul_nonneg B.hp pz)]
def upper (L M : ℝ) := max 1 (max (B.M*B.K*exp (B.γ*B.K)) (2*L*M/B.γ))
theorem price {p M e L : ℝ} (P : Profile m p M) (c : Constants m p M e L) (n : ℕ)
    (T : ℝ) (ht : n*P.rho ≤ T) :
    B.M*B.spend T ≤ B.upper L M * exp (-(n*P.sigma/B.upper L M)) := by
  have hp := B.pos
  have h1 : 1 ≤ B.upper L M := le_max_left _ _
  have pp := zero_lt_one.trans_le h1
  have a : B.M*B.K*exp (B.γ*B.K) ≤ B.upper L M := (le_max_left _ _).trans (le_max_right _ _)
  have b : 2*L*M/B.γ ≤ B.upper L M := (le_max_right _ _).trans (le_max_right _ _)
  have s : n*P.sigma/B.upper L M ≤ B.γ*T := by
    rw [div_le_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_left (P.sigma_upper c) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ B.gp).mp b)
        (mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) P.rho_nn),
      mul_le_mul_of_nonneg_left ht (mul_pos B.gp pp).le]
  have h := mul_le_mul a (exp_le_exp.mpr (neg_le_neg s)) (exp_pos _).le pp.le
  rwa [mul_assoc (B.M*B.K),←exp_add,show B.γ*B.K + -(B.γ*T) = -(B.γ*(T-B.K)) by ring,
    mul_assoc B.M] at h
end Funds
end DegreeLaw
