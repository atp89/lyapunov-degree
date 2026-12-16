module

public import Quintic

@[expose] public section

open Real Collision
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w : ℝ}

theorem cartesian_lower (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ F H, Rotates F H (angular Y d) →
    ∀ j, PolynomialCert F H j → scale P.rho d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := proxy_law m pp pm pw
  exact ⟨B,τ,hb,pt,fun P Y f s d hd F H rot j h => v P Y f s d hd j ((cartesian rot).mp h)⟩

def target (s d C : ℝ) : ℕ := ⌈2*C*scale s d⌉₊
def Funds.reserve (B : Funds m) := max (B.M*B.K*exp (B.γ*B.K)) (1/B.γ)

theorem one_upper {d C : ℝ} (P : Profile m p M) {G : ℝ → ℝ} (B : Funds m)
    (hc : 1 ≤ C) (le : B.reserve ≤ C) (hd : 0 < d)
    (h : Inputs P G d B (target P.rho d C)) :
    Cert G (2*target P.rho d C) := by
  let n := target P.rho d C
  have pc := zero_lt_one.trans_le hc
  have pn := P.rho_nn
  have sp : 0 < scale P.rho d := pos_of_mul_pos_left
    (zero_lt_one.trans_le (Collision.base pn hd)) (by positivity : 0 ≤ d+P.rho)
  have f : 2*C*scale P.rho d ≤ (n:ℝ) := Nat.le_ceil _
  have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_of_lt_of_le (by positivity) f)
  obtain ⟨T,r,μ,a,b,ht,ge,hm,R,⟨u⟩⟩ := h
  have a1 : B.M*B.K*exp (B.γ*B.K) ≤ C := (le_max_left _ _).trans le
  have a2 : 1 ≤ C*B.γ := (div_le_iff₀ B.gp).mp ((le_max_right _ _).trans le)
  have t : n*P.rho/C ≤ B.γ*T := by
    rw [div_le_iff₀ pc]
    change (n:ℝ)*P.rho ≤ T at ge
    linarith only [ge,mul_le_mul_of_nonneg_right a2 (B.pos.le.trans ht)]
  have bound := mul_le_mul a1 (exp_le_exp.mpr (neg_le_neg t)) (exp_pos _).le pc.le
  rw [mul_assoc (B.M*B.K),←exp_add,show B.γ*B.K + -(B.γ*T) = -(B.γ*(T-B.K)) by ring,
    mul_assoc B.M] at bound
  exact homogeneous (by change 0 < 2*n;omega) (construct (u.toBlocks P.many ht hm R)
    (lt_of_le_of_lt (u.price.trans bound) (Collision.upper hc pn hd f)))

def degreeBounds (F H : FieldFn) (s d C : ℝ) : Prop :=
  ∃ D : ℕ, PolynomialCert F H D ∧ (∀ j, PolynomialCert F H j → D ≤ j) ∧
    scale s d ≤ C*D ∧ (D:ℝ) ≤ (4*C+4)*scale s d

/-- Only one degree needs contour data. The class constants and lower
threshold are chosen before the analytic data or the actual field. -/
theorem single_test (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ ε₀ τ L : ℝ, 0 < ε₀ ∧ 0 < τ ∧ 1 ≤ L ∧
    ∀ (B : Funds m) (C : ℝ), L ≤ C → B.reserve ≤ C →
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    (∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ContourData P Y d ε B (target P.rho d C)) →
    degreeBounds F H P.rho d C := by
  classical
  obtain ⟨L,τ,pl,pt,v⟩ := cartesian_lower m pp pm pw
  obtain ⟨ε₀,pε,wave⟩ := resolve m
  refine ⟨ε₀,min τ 1,L,pε,lt_min pt one_pos,pl,?_⟩
  rintro B C lc le P Y f sm d hd du F H rot ⟨ε,pe,es,h⟩
  let n := target P.rho d C
  have cert : PolynomialCert F H (2*n) := (cartesian rot).mpr
    (one_upper P B (pl.trans lc) le hd (to_inputs (wave ε pe es) h))
  have wit : ∃ k, PolynomialCert F H k := ⟨_,cert⟩
  let k := Nat.find wit
  have hk : PolynomialCert F H k := Nat.find_spec wit
  refine ⟨k,hk,fun i hi => Nat.find_min' wit hi,?_,?_⟩
  · exact (v P Y f (le_min_iff.mp sm).1 d hd F H rot k hk).trans
      (mul_le_mul_of_nonneg_right lc (Nat.cast_nonneg _))
  have u : (k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show k ≤ 2*n from Nat.find_min' wit cert)
  have pn := P.rho_nn
  have pc := zero_lt_one.trans_le (pl.trans lc)
  have sp : 0 < scale P.rho d := pos_of_mul_pos_left
    (zero_lt_one.trans_le (Collision.base pn hd)) (by positivity : 0 ≤ d+P.rho)
  have r : (n:ℝ) < 2*C*scale P.rho d + 1 := Nat.ceil_lt_add_one (by positivity)
  have s : d+P.rho ≤ 2 := by linarith [(le_min_iff.mp sm).2]
  linarith only [u,r,Collision.base pn hd,mul_le_mul_of_nonneg_left s sp.le]
end DegreeLaw
