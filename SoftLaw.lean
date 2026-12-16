module

public import SplitBridge

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision Pulse DegreeLaw DegreeLaw.Tail
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e a C K T r : ℝ} {V U W R : ℂ → ℂ}
  {n : ℕ} {G : ℝ → ℝ} {d : ℝ}
-- V and W are complex angular functions, v and w their doubled real traces.
structure Link (g : Geometry (Fin m)) (G : ℝ → ℝ) (n : ℕ) (d r e a C K T : ℝ)
    (V U W R : ℂ → ℂ) where
  phase : Phase g e a V U
  window : Window g e K C W R
  limits : Limits g e K T r
  tiny : price m C e a T ≤ 1/8
  tax : ℝ
  gain : ℝ → ℝ
  Q : ℝ → ℝ
  Z : ℝ → ℂ
  pos : ∀ t, 0 < Q t
  vn : ∀ t, 0 ≤ gain t
  der : ∀ t, HasDerivAt Q (2*(tax-n*d-gain t-n*G t)*Q t) t
  factor : ∀ t, Z t * restrict V t = diskArg t ^ n * Q t
  an : AnalyticTrace Z
  spectrum : Spectrum W R V
  L : ℝ
  A : ℝ
  q : ℝ
  pl : 0 ≤ L
  pa : 0 ≤ A
  size : ∀ t, ‖restrict W t‖ ≤ L*weight g K (2*t)
  speed : ∀ t, ‖deriv (restrict V) t‖ ≤ A*g.Y (2*t)/g.D (2*t)
  smooth : ∀ t, ‖deriv (restrict W) t‖ ≤ A*‖restrict W t‖/g.D (2*t)
  reserve : 4*price m C e a T*(L*m) ≤ 1/2
  spend : L*(4*price m C e a T*(2*A+1)) ≤ q
  fund : ∀ t, q*K*OneWindow.H g (2*t) ≤ gain t
theorem restrD {F : ℂ → ℂ} (h : Local g e F) (pe : 0 < e) :
    Differentiable ℝ (restrict F) := by
  intro t
  have hp := posD g (2*t)
  have f := (h.2 (2*t)).differentiableAt (ball_mem_nhds _ (by positivity))
  exact (f.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul 2).ofReal_comp).differentiableAt
def finish (u : Link g G n d r e a C K T V U W R) :
    Ingredients g G n d r (cost C) (rate m e a) T (thin m e) (coeff (symA V W)) (coeff (symB V W R)) where
  seed := packet u.phase u.window u.limits _ (Or.inl rfl)
  pair := packet u.phase u.window u.limits _ (Or.inr rfl)
  small := u.tiny
  price := u.tax
  V := u.gain
  Q := u.Q
  v := restrict V
  W := restrict W
  Z := u.Z
  unit t := u.phase.unit (2*t)
  pos := u.pos
  vn := u.vn
  der := u.der
  factor := u.factor
  an := u.an
  split := splitFrom u.phase u.window u.limits u.spectrum
  dv := restrD (phaseLocal u.phase) u.phase.pe
  dw := restrD u.window.first u.phase.pe
  alignA := aligned u.phase u.window u.limits _ (Or.inl rfl)
  alignB := aligned u.phase u.window u.limits _ (Or.inr rfl)
  K := K
  L := u.L
  A := u.A
  q := u.q
  pk := zero_lt_one.trans_le u.window.wk
  kt := u.limits.kt
  pl := u.pl
  pa := u.pa
  size := u.size
  speed := u.speed
  smooth := u.smooth
  reserve := u.reserve
  spend := u.spend
  fund := u.fund
theorem certificate (u : Link g G n d r e a C K T V U W R)
    (hd : u.tax < n*d) : Hom G (2*n) true := Pulse.polynomial (finish u) hd
def Input (m : ℕ) (G : ℝ → ℝ) (n : ℕ) (d L ρ : ℝ) : Prop :=
  ∃ (g : Geometry (Fin m)) (r e a C K T : ℝ) (V U W R : ℂ → ℂ)
     (u : Link g G n d r e a C K T V U W R), u.tax ≤ L*exp (-(n*ρ/L))
theorem conditionalLaw {p M w : ℝ} (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ L : ℝ, 0 < τ ∧ 1 ≤ L ∧ ∀ B : ℝ, L ≤ B →
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    Input m (angular Y d) (target P.rho d B) d B P.rho →
    degreeBounds F H P.rho d B := by
  obtain ⟨τ,L,pt,pl,h⟩ := Pulse.refinedLaw m pp pm pw
  refine ⟨τ,L,pt,pl,?_⟩
  rintro B lb P Y matchY sm d pd dd F H rot ⟨g,r,e,a,C,K,T,V,U,W,R,u,hp⟩
  exact h B lb P Y matchY sm d pd dd F H rot ⟨g,r,cost C,rate m e a,T,thin m e,_,_,finish u,hp⟩
end Soft
