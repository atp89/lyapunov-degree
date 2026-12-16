module

public import Contour

@[expose] public section

open Collision Real Metric Finset Balanced MeasureTheory Set
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w L ε d : ℝ} {Y : ℂ → ℂ}
def ContourData (P : Profile m p M) (Y : ℂ → ℂ) (d ε : ℝ) (B : Funds m) (n : ℕ) : Prop :=
  ∃ (T C : ℝ) (g : Geometry (Fin m)) (D : Chart g ε B.γ T)
    (a : Fin m → ℂ → ℂ) (b : Fin m → Fin m → ℂ → ℂ),
    B.K ≤ T ∧ n*P.rho ≤ T ∧ 0 ≤ C ∧ amp m C ε B.γ ≤ B.A ∧
    (∀ i, Piece D C i (a i)) ∧ (∀ i j, Piece D C i (b i j)) ∧
    Nonempty (Corrector (angular Y d) n d B T g.r g.mass
      (fun i => project (a i)) (fun i j => project (b i j)))
theorem to_inputs {P : Profile m p M} {B : Funds m} {n : ℕ}
    (res : Resolved m ε) (h : ContourData P Y d ε B n) :
    Inputs P (angular Y d) d B n := by
  obtain ⟨T,C,g,D,a,b,ht,lo,pc,cap,pa,pb,k⟩ := h
  have v := res B C T pc cap ht g D
  refine ⟨T,g.r,g.mass,fun i => project (a i),fun i j => project (b i j),ht,lo,D.mass,?_,k⟩
  exact ⟨fun i => (g.circ i).pos,fun i => (v i _ (pa i)).1,fun i j => (v i _ (pb i j)).1,
    fun i => (v i _ (pa i)).2,fun i j => (v i _ (pb i j)).2⟩
def minimum (P : Profile m p M) (Y : ℂ → ℂ) (d C : ℝ) :=
  ∃ D : ℕ, Cert (angular Y d) D ∧ (∀ j, Cert (angular Y d) j → D ≤ j) ∧
    scale P.sigma d ≤ C*D ∧ (D:ℝ) ≤ (4*C+4)*scale P.sigma d
/-- Uniform in the generator and profile. The contour and splitting inputs
remain explicit. In particular there is no assumption quantifying over
certificates, no estimate on a minimum degree and no assumed fixed point. -/
theorem conditional_law (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ ε₀ τ : ℝ, 0 < ε₀ ∧ 0 < τ ∧
    ∀ B : Funds m, ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Generator P w Y → P.sigma ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 →
      (∀ n : ℕ, N ≤ n → ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ContourData P Y d ε B n) →
      minimum P Y d C := by
  obtain ⟨e,L,c⟩ := constants m pp pm
  obtain ⟨k,τ,kp,pt,st,ready⟩ := uniform_patches c pw
  obtain ⟨ε₀,pε,wave⟩ := resolve m
  refine ⟨ε₀,τ,pε,pt,?_⟩
  intro B N
  let j := max k N
  let D := barrier m M L p e
  let A := B.upper L M
  let C := max A (max (2*(j:ℝ)) (lowerB D j))
  have da : 1 ≤ A := le_max_left _ _
  have pc : 1 ≤ C := da.trans (le_max_left _ _)
  refine ⟨C,pc,?_⟩
  intro P Y F sm d hd hd1 h
  have pa : patchFamily (angular Y d) P.sigma d D 0 j :=
    fun n hn => ready P d _ (F.basis d) sm n ((le_max_left _ _).trans hn)
  have bu : blockFamily (angular Y d) P.sigma d A j := by
    apply block_family P c B
    intro n hn
    obtain ⟨ε,po,le,proof⟩ := h n ((le_max_right _ _).trans hn)
    exact to_inputs (wave ε po le) proof
  have lo : lowerB D j ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have sub : max (lowerC D*j) (4*π*exp (lowerC D)*j) ≤ C := (le_max_right _ _).trans lo
  have hj : 0 < j := kp.trans_le (le_max_left _ _)
  have nD : 0 ≤ D := (bpos c).le
  have ps := P.sigma_nn pp
  exact conditional_degree _ _ _ C (F.floor d) ps (sm.trans st) hd hd1 pc
    (assemble hj nD le_rfl (zero_lt_one.trans_le da) ps (sm.trans st) hd hd1 pa bu
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans sub) ((le_max_right _ _).trans sub))
end DegreeLaw
