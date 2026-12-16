module

public import DiskPhase
public import CollisionAssembly

@[expose] public section

open Real OneWindow Collision Metric Set Finset DegreeLaw
open Balanced (Geometry)
noncomputable section
namespace Soft
variable {m : ℕ} {a e M K γ b q l : ℝ} {n : ℕ} {G : ℝ → ℝ} {d ρ : ℝ}
structure Seed (m : ℕ) (G : ℝ → ℝ) (n : ℕ) (d ρ a q l e M b K γ : ℝ) where
  g : Geometry (Fin m)
  nEq : g.n = n
  U : ℂ → ℂ
  Y : ℂ → ℂ
  ordered : Data g e a q l U
  massK : ordered.K=K
  massR : ordered.rho=ρ
  massG : ordered.gamma=γ
  maxM : ordered.M ≤ M
  narrow : Narrow g e
  masses : ∀ i, max K (n*ρ) ≤ g.mass i
  localU : Local g e U
  disk : Disk Y
  speed : ∀ s : ℝ, U s = ((n:ℝ)+(dv Y s).re:ℝ)
  tax : ℝ
  gain : ℝ → ℝ
  drift : ∀ t, (dv Y (2*t)).im = tax-n*d-gain t-n*G t
  fund : ∀ t, fade n K ρ b γ*K*OneWindow.H g (2*t) ≤ gain t
def speedBudget (m : ℕ) (M l e : ℝ) := max (2*speedC m M l) (1/e)
theorem floorExists (g : Geometry (Fin m)) : ∃ r : ℝ, 0 < r ∧ ∀ s, r ≤ g.D s := by
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image univ g.r ⟨g.j 0,mem_univ _⟩
  exact ⟨g.r i,(g.circ i).pos,fun s => (mi (g.j s) (mem_univ _)).trans ((g.circ _).le s)⟩
theorem buildSeed (u : Seed m G n d ρ a q l e M b K γ) (pk : 1 ≤ K) (pb : 0 < b) :
    ∃ r, ∃ h : Construction m G n d ρ r a q l e (lowerC m) (upperC m) (speedBudget m M l e) b K γ,
    h.tax = u.tax := by
  have p := fromOrdered u.ordered (phasePer n u.Y) (phaseUnit n u.Y) (phaseD u.disk u.speed) u.localU
  have w := winWindow u.narrow pk
  obtain ⟨r,pr,hr⟩ := floorExists u.g
  have j : Limits u.g e K (max K (n*ρ)) r :=
    ⟨u.ordered.pe,by linarith [u.ordered.se],u.ordered.cap,le_max_left _ _,u.masses,pr,hr⟩
  have kp := zero_lt_one.trans_le pk
  refine ⟨r,{
    g := u.g
    nEq := u.nEq
    v := realPhase n u.Y
    U := u.U
    W := win u.g K
    R := reflect (win u.g K)
    ordered := u.ordered
    massK := u.massK
    massR := u.massR
    massG := u.massG
    per := phasePer _ _
    unit := phaseUnit _ _
    realODE := phaseD u.disk u.speed
    localU := u.localU
    window := w
    limits := j
    tax := u.tax
    gain := u.gain
    Q := amp u.Y
    Z := analyticZ u.Y
    pos := fun t => exp_pos _
    vn := fun t => le_trans (by have := posH u.g (2*t);unfold fade;positivity) (u.fund t)
    der := amplitudeD u.disk u.drift
    factor := identity _ _ _
    an := boundaryAnalytic u.disk
    spectrum := rationalSpectrum p u.narrow pk j
    size := fun t => (winSize u.g u.narrow.hr kp (2*t)).2
    speed := fun t => (upperSpeed u.ordered u.maxM p t).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (posY u.g _).le) (posD u.g _).le)
    smooth := fun t => (slopeEstimate w.first w.changeW j.pe t).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (posD u.g _).le)
    fund := u.fund },rfl⟩
theorem uniformSeed (pa : 0 < a) (pe : 0 < e) (pb : 0 < b) (hm : 1 ≤ (m:ℝ))
    (pq : 0 < q) (pl : 0 < l) (M : ℝ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ γ : ℝ, 0 ≤ γ →
    γ ≤ rate m e (baseRate m a q l) →
    ∀ G n d ρ, ∀ h : Seed m G n d ρ a q l e M b K γ,
    ∀ B, h.tax ≤ B*exp (-(n*ρ/B)) → Input m G n d B ρ := by
  have pc : 0 < lowerC m := by unfold lowerC;positivity
  have pu : 0 ≤ upperC m := by unfold upperC Balanced.L;positivity
  have pv : 0 ≤ speedBudget m M l e := (by positivity : 0 ≤ 1/e).trans (le_max_right _ _)
  obtain ⟨k,pk,hk⟩ := uniformConstruction pc pe pa pu pv pb hm pq pl
  refine ⟨k,pk,?_⟩
  intro K hK γ pg lg G n d ρ h B hb
  obtain ⟨r,v,eq⟩ := buildSeed h (pk.trans hK) pb
  exact hk K hK γ pg lg G n d ρ r v B (eq.trans_le hb)
end Soft
