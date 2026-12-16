module

public import GlobalLaw

@[expose] public section

open Real Collision DegreeLaw Balanced
noncomputable section
namespace OneWindow
variable {m : ℕ} {p M w : ℝ}

def Witness (m : ℕ) (G : ℝ → ℝ) (n : ℕ) (d L ρ : ℝ) : Prop :=
  ∃ (g : Geometry (Fin m)) (r C c T ε : ℝ) (a b : ℕ → ℂ)
     (u : Evidence g G n d r C c T ε a b), u.price ≤ L*exp (-(n*ρ/L))

theorem conditionalLaw (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ L : ℝ, 0 < τ ∧ 1 ≤ L ∧ ∀ B : ℝ, L ≤ B →
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    Witness m (angular Y d) (target P.rho d B) d B P.rho →
    degreeBounds F H P.rho d B := by
  classical
  obtain ⟨L,τ,pl,pt,v⟩ := cartesian_lower m pp pm pw
  refine ⟨min τ 1,L,lt_min pt one_pos,pl,?_⟩
  rintro B lc P Y f sm d hd du F H rot ⟨g,r,C,c,T,ε,a,b,u,pr⟩
  let n := target P.rho d B
  have pn := P.rho_nn
  have pc := zero_lt_one.trans_le (pl.trans lc)
  have sp : 0 < scale P.rho d := pos_of_mul_pos_left
    (zero_lt_one.trans_le (Collision.base pn hd)) (by positivity : 0 ≤ d+P.rho)
  have l : 2*B*scale P.rho d ≤ (n:ℝ) := Nat.le_ceil _
  have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_of_lt_of_le (by positivity) l)
  have cert : PolynomialCert F H (2*n) := (cartesian rot).mpr
    (homogeneous (by omega) (certificate u (pr.trans_lt (Collision.upper (pl.trans lc) pn hd l))))
  have wit : ∃ k, PolynomialCert F H k := ⟨_,cert⟩
  let k := Nat.find wit
  have hk : PolynomialCert F H k := Nat.find_spec wit
  refine ⟨k,hk,fun i hi => Nat.find_min' wit hi,?_,?_⟩
  · exact (v P Y f (le_min_iff.mp sm).1 d hd F H rot k hk).trans
      (mul_le_mul_of_nonneg_right lc (Nat.cast_nonneg _))
  have ul : (k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show k ≤ 2*n from Nat.find_min' wit cert)
  have rd : (n:ℝ) < 2*B*scale P.rho d + 1 := Nat.ceil_lt_add_one (by positivity)
  have s : d+P.rho ≤ 2 := by linarith [(le_min_iff.mp sm).2]
  linarith only [ul,rd,Collision.base pn hd,mul_le_mul_of_nonneg_left s sp.le]
end OneWindow
