module

public import BudgetLimit

@[expose] public section

open Balanced Real OneWindow Collision DegreeLaw DegreeLaw.Tail
noncomputable section
namespace Soft
variable {m : ℕ} {a e C A L K T γ b q l : ℝ} {n : ℕ} {G : ℝ → ℝ} {d r ρ : ℝ}
structure Construction (m : ℕ) (G : ℝ → ℝ) (n : ℕ) (d ρ r a q l e C L A b K γ : ℝ) where
  g : Geometry (Fin m)
  nEq : g.n = n
  v : ℝ → ℂ
  U : ℂ → ℂ
  W : ℂ → ℂ
  R : ℂ → ℂ
  ordered : Data g e a q l U
  massK : ordered.K=K
  massR : ordered.rho=ρ
  massG : ordered.gamma=γ
  per : Function.Periodic v (2*π)
  unit : ∀ t, ‖v t‖=1
  realODE : ∀ s : ℝ, HasDerivAt v (Complex.I*U s*v s) s
  localU : Local g e U
  window : Window g e K C W R
  limits : Limits g e K (max K (n*ρ)) r
  tax : ℝ
  gain : ℝ → ℝ
  Q : ℝ → ℝ
  Z : ℝ → ℂ
  pos : ∀ t, 0 < Q t
  vn : ∀ t, 0 ≤ gain t
  der : ∀ t, HasDerivAt Q (2*(tax-n*d-gain t-n*G t)*Q t) t
  factor : ∀ t, Z t * restrict (extend v U) t = diskArg t ^ n * Q t
  an : AnalyticTrace Z
  spectrum : Spectrum W R (extend v U)
  size : ∀ t, ‖restrict W t‖ ≤ L*weight g K (2*t)
  speed : ∀ t, ‖deriv (restrict (extend v U)) t‖ ≤ A*g.Y (2*t)/g.D (2*t)
  smooth : ∀ t, ‖deriv (restrict W) t‖ ≤ A*‖restrict W t‖/g.D (2*t)
  fund : ∀ t, fade n K ρ b γ*K*OneWindow.H g (2*t) ≤ gain t

theorem uniformConstruction (pc : 0 < C) (pe : 0 < e) (pa : 0 < a) (pL : 0 ≤ L)
    (pA : 0 ≤ A) (pb : 0 < b) (hm : 1 ≤ (m:ℝ)) (pq : 0 < q) (pl : 0 < l) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ γ : ℝ, 0 ≤ γ →
    γ ≤ rate m e (baseRate m a q l) →
    ∀ G n d ρ r, ∀ h : Construction m G n d ρ r a q l e C L A b K γ,
    ∀ B, h.tax ≤ B*exp (-(n*ρ/B)) → Input m G n d B ρ := by
  have p : 0 < baseRate m a q l :=
    div_pos (Ordered.floorK_pos pa pq pl) (by positivity)
  obtain ⟨K₀,h₀,lim⟩ := reserveLimit pc pe p pL pA pb hm
  refine ⟨K₀,h₀,?_⟩
  intro K hk γ pg cg G n d ρ r h B upper
  obtain ⟨sm,res,sp⟩ := lim K hk (max K (n*ρ)) (le_max_left _ _) γ pg cg
  let u : Link h.g G n d r e (baseRate m a q l) C K (max K (n*ρ)) (extend h.v h.U) h.U h.W h.R :=
    { phase := fromOrdered h.ordered h.per h.unit h.realODE h.localU
      window := h.window
      limits := h.limits
      tiny := sm
      tax := h.tax
      gain := h.gain
      Q := h.Q
      Z := h.Z
      pos := h.pos
      vn := h.vn
      der := h.der
      factor := h.factor
      an := h.an
      spectrum := h.spectrum
      L := L
      A := A
      q := fade n K ρ b γ
      pl := pL
      pa := pA
      size := h.size
      speed := h.speed
      smooth := h.smooth
      reserve := res
      spend := sp
      fund := h.fund }
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,u,upper⟩
end Soft
