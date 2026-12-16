module

public import Basis

@[expose] public section

open Real Collision Metric
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w e L d : ℝ} {P : Profile m p M}
variable {G : ℝ → ℝ}
def ratio (m : ℕ) (p e : ℝ) := 1+4^m*Ordered.J^m/(p*e)
def barrier (m : ℕ) (M L p e : ℝ) := Basis.K m M L * ratio m p e
theorem ratio_one (c : Constants m p M e L) : 1 ≤ ratio m p e := by
  have := Ordered.jp
  have := c.pp
  have := c.pe
  exact le_add_of_nonneg_right (by positivity)
theorem rho_le (c : Constants m p M e L) (P : Profile m p M) :
    P.rho ≤ ratio m p e * P.sigma := by
  have pp := mul_pos c.pp c.pe
  have cmp := P.sigma_lower c
  rw [mul_comm (p*e),←le_div_iff₀ pp] at cmp
  unfold ratio
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact cmp.trans (le_add_of_nonneg_left (P.sigma_nn c.pp))
theorem Kpos (c : Constants m p M e L) : 0 < Basis.K m M L := by
  have lp : 0 < L := by linarith [c.pl]
  have pm := c.pm
  unfold Basis.K StripPhase.bound;positivity
theorem bpos (c : Constants m p M e L) : 0 < barrier m M L p e :=
  mul_pos (Kpos c) (lt_of_lt_of_le zero_lt_one (ratio_one c))

theorem uniform_patches (c : Constants m p M e L) (pw : 0 < w) :
    ∃ (N : ℕ) (τ : ℝ), 0 < N ∧ 0 < τ ∧ τ ≤ 1 ∧
    ∀ (P : Profile m p M) (d : ℝ) (G : ℝ → ℝ), Basis P w d G → P.sigma ≤ τ →
      patchFamily G P.sigma d (barrier m M L p e) 0 N := by
  have lp : 0 < L := by linarith [c.pl]
  have pr := lt_of_lt_of_le zero_lt_one (ratio_one c)
  obtain ⟨N,τ,np,pt,size⟩ := uniform_radius m
    (show 0 < min (π/2) (min w 1) / (32*L) by positivity)
  refine ⟨N,min 1 (τ/ratio m p e),np,by positivity,min_le_left _ _,?_⟩
  intro P d G F s n hn
  have h := (le_div_iff₀ pr).mp (s.trans (min_le_right _ _))
  have small : P.rho ≤ τ := (rho_le c P).trans (by rwa [mul_comm])
  obtain ⟨R,pos,bi,eq,pow⟩ := radius_control (P.off_nn P.index) (P.bn P.index) (np.trans_le hn)
  have bound := size n hn R P.rho pos.le small pow
  rw [le_div_iff₀ (by positivity),mul_comm R] at bound
  obtain ⟨v⟩ := F.patch c n (np.trans_le hn) pos bi (bound.trans (min_le_right _ _)) eq
  refine ⟨_,_,F.weight n,⟨⟨v.a,v.r,v.rpos,v.f,v.point,v.analytic,v.edge,?_,v.near,v.above,v.grow⟩⟩⟩
  intro z hz hzi
  apply (v.cap z hz hzi).trans
  unfold barrier
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Kpos c).le
  linarith only [ratio_one c,mul_le_mul_of_nonneg_left (rho_le c P) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

def lowerC (D : ℝ) := 4*(1+D+0)
def lowerB (D : ℝ) (N : ℕ) :=
  max 1 (max (lowerC D*N) (4*π*exp (lowerC D)*N))
theorem lower_estimate {s D : ℝ} {N : ℕ} (np : 0 < N) (nn : 0 ≤ D)
    (pa : patchFamily G s d D 0 N) (hs : 0 ≤ s) (hd : 0 < d)
    (n : ℕ) (pn : 0 < n) (hom : Hom G (2*n) false) :
    exp (-(lowerB D N*(n*s))) / lowerB D N ≤ n*d := by
  have big : N ≤ N*n := by simpa using Nat.mul_le_mul_left N pn
  obtain ⟨Q,W,w,⟨v⟩⟩ := pa (N*n) big
  have u := weak_power hom N
  rw [show N*(2*n) = 2*(N*n) by ring] at u
  have r := lower_raw w (localTest v nn le_rfl (by positivity)) hd (by omega) u
  push_cast at r
  have h : 1 ≤ lowerB D N := le_max_left _ _
  have low : lowerC D*N ≤ lowerB D N := (le_max_left _ _).trans (le_max_right _ _)
  have hi : 4*π*exp (lowerC D)*N ≤ lowerB D N := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ (by linarith)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (n:ℝ)*d))
  apply le_trans (b := exp (-(lowerC D+lowerC D*(N*n*s))) * exp (lowerC D))
  · rw [←exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ (n:ℝ)*s)]
  · unfold lowerC
    linarith only [mul_le_mul_of_nonneg_right r (exp_pos (4*(1+D+0))).le]

theorem uniform_obstruction (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧ ∀ (P : Profile m p M) (d : ℝ) (G : ℝ → ℝ),
      Basis P w d G → P.sigma ≤ τ → 0 < d → (∃ l, ∀ t, l ≤ G t) →
      ∀ j, Cert G j → scale P.sigma d ≤ B*j := by
  obtain ⟨e,L,c⟩ := constants m pp pm
  obtain ⟨N,τ,np,pt,_,f⟩ := uniform_patches c pw
  let B := lowerB (barrier m M L p e) N
  have h : 1 ≤ B := le_max_left _ _
  refine ⟨B,τ,h,pt,?_⟩
  intro P d G F small hd floor j cert
  obtain ⟨n,pn,eq,hom⟩ := leading_form floor cert
  have estimate := lower_estimate np (bpos c).le (f P d G F small) (P.sigma_nn pp) hd n pn hom
  have v := lower h (P.sigma_nn pp) hd (by positivity : (0:ℝ) ≤ n) estimate
  rw [eq];push_cast;linarith
end DegreeLaw
