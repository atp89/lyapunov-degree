module

public import FieldSeed

@[expose] public section

open Real Collision Metric Finset DegreeLaw
noncomputable section
namespace Soft
theorem placedLaw {m : ℕ} (hm : 0 < m) {p M w gap : ℝ} (pp : 0 < p) (pm : 0 < M) (pw : 0 < w)
    (pg : 0 < gap) (mg : gap ≤ 1/4) :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → Placement P gap → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    degreeBounds F H P.rho d B := by
  obtain ⟨τ,L,pt,pl,law⟩ := Soft.conditionalLaw m pp pm pw
  obtain ⟨q,l,e,t⟩ := tune m pp pm pw pg mg
  have pq := t.pq
  have ll := t.pl
  have pe := t.pe
  have pb : 0 < subsidy m l q := by unfold subsidy;positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨K,pk,buy⟩ := uniformSeed pp pe pb hm' pq ll (capM M w)
  let γ := rate m e (baseRate m p q l)
  have pa : 0 < baseRate m p q l := div_pos (Ordered.floorK_pos pp pq ll) (by positivity)
  have hγ : 0 < γ := by
    have hl : 0 < Balanced.L := by unfold Balanced.L;positivity
    unfold γ rate thin Soft.scale;positivity
  let R := q^m*q*gap
  have pr : 0 < R := by unfold R;positivity
  let B := max L (max K (max (K/R^(2*m+1)) (max (1/γ) (K*l*m*exp (γ*K)))))
  have f : L ≤ B ∧ K ≤ B ∧ K/R^(2*m+1) ≤ B ∧ 1/γ ≤ B ∧ K*l*m*exp (γ*K) ≤ B := by
    simp only [←max_le_iff];exact le_rfl
  have bg := pl.trans f.1
  have bp := zero_lt_one.trans_le bg
  refine ⟨min τ 1,B,by positivity,bg,?_⟩
  intro P Y F place sm d pd dd X Z rot
  rw [le_min_iff] at sm
  apply law B f.1 P Y F sm.1 d pd dd X Z rot
  have val := enough P sm.2 pd dd bp
  obtain ⟨u,b⟩ := chooseSites P pk (f.2.1.trans val) pr (f.2.2.1.trans val)
  apply buy K le_rfl γ hγ.le le_rfl _ _ _ _ (u.seed t F place b hγ.le d) B
  exact taxBound pq t.oq ll pk hγ P.rho_nn bp f.2.2.2.2 f.2.2.2.1
end Soft
