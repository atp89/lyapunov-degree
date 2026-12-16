module

public import BudgetFlow

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real Balanced
open scoped ComplexConjugate
noncomputable section
namespace Pulse
theorem purchase {m : ℕ} (g : Geometry (Fin m)) (s : ℝ)
    {K q b L A V U W J : ℝ} (pk : 0 < K) (hy : 1 ≤ g.Y s) (pb : 0 ≤ b)
    (pl : 0 ≤ L) (pa : 0 ≤ A) (pw : 0 ≤ W)
    (size : W ≤ L*weight g K s) (speed : U ≤ A*g.Y s/g.D s)
    (smooth : J ≤ A*W/g.D s)
    (spend : L*(4*b*(2*A+1)) ≤ q) (fund : q*K*H g s ≤ V) :
    2*((U*W+J)*(2*b)+W*(2*b/g.D s)) ≤ V := by
  have pd := posD g s
  apply le_trans _ (OneWindow.pay g s pk pw pl size (le_refl _) (by positivity) spend fund)
  have f := mul_le_mul_of_nonneg_right speed pw
  have h := mul_le_mul_of_nonneg_right (add_le_add f smooth) (show 0 ≤ 2*b by positivity)
  have z := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)
  apply le_trans (b:=2*((A*g.Y s/g.D s*W+A*W/g.D s)*(2*b)+W*(2*b/g.D s))) (by linarith only [z])
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ b*W*(A+1) by positivity)]
variable {m : ℕ} {g : Geometry (Fin m)} {n : ℕ} {G : ℝ → ℝ} {a b : ℕ → ℂ}
  {d r C c T ε : ℝ}
structure Ingredients (g : Geometry (Fin m)) (G : ℝ → ℝ) (n : ℕ) (d r C c T ε : ℝ)
    (a b : ℕ → ℂ) where
  seed : Packet g r C c T ε a
  pair : Packet g r C c T ε b
  small : budget m C c T ε ≤ 1/8
  price : ℝ
  V : ℝ → ℝ
  Q : ℝ → ℝ
  v : ℝ → ℂ
  W : ℝ → ℂ
  Z : ℝ → ℂ
  unit : ∀ t, ‖v t‖ = 1
  pos : ∀ t, 0 < Q t
  vn : ∀ t, 0 ≤ V t
  der : ∀ t, HasDerivAt Q (2*(price-n*d-V t-n*G t)*Q t) t
  factor : ∀ t, Z t * v t = diskArg t ^ n * Q t
  an : AnalyticTrace Z
  split : Split v (fun _ : Fin 1 => W) (fun _ _ => 1) (U0 a) (U1 b)
  dv : Differentiable ℝ v
  dw : Differentiable ℝ W
  alignA : Aligned seed
  alignB : Aligned pair
  K : ℝ
  L : ℝ
  A : ℝ
  q : ℝ
  pk : 0 < K
  kt : K ≤ T
  pl : 0 ≤ L
  pa : 0 ≤ A
  size : ∀ t, ‖W t‖ ≤ L*weight g K (2*t)
  speed : ∀ t, ‖deriv v t‖ ≤ A*g.Y (2*t)/g.D (2*t)
  smooth : ∀ t, ‖deriv W t‖ ≤ A*‖W t‖/g.D (2*t)
  reserve : 4*budget m C c T ε*(L*m) ≤ 1/2
  spend : L*(4*budget m C c T ε*(2*A+1)) ≤ q
  fund : ∀ t, q*K*H g (2*t) ≤ V t
def assemble (u : Ingredients g G n d r C c T ε a b) : Evidence g G n d r C c T ε a b where
  seed := u.seed
  pair := u.pair
  small := u.small
  price := u.price
  V := u.V
  Q := u.Q
  v := u.v
  W := u.W
  Z := u.Z
  unit := u.unit
  pos := u.pos
  vn := u.vn
  der := u.der
  factor := u.factor
  an := u.an
  split := u.split
  dv := u.dv
  dw := u.dw
  tiny t := by
    have h := (sandwich g u.pk u.kt u.seed.floor (2*t)).2.1
    rw [Fintype.card_fin] at h
    exact (mul_le_mul_of_nonneg_left ((u.size t).trans (mul_le_mul_of_nonneg_left h u.pl))
      (mul_nonneg (by norm_num) (bn u.seed))).trans u.reserve
  localRate t := 2*budget m C c T ε/g.D (2*t)
  slope := localSlope u.seed u.pair u.alignA u.alignB u.small
  pay t := purchase g (2*t) u.pk (u.seed.pt.trans (above g _ u.seed.floor)) (bn u.seed)
    u.pl u.pa (norm_nonneg _) (u.size t) (u.speed t) (u.smooth t) u.spend (u.fund t)
theorem polynomial (u : Ingredients g G n d r C c T ε a b)
    (hd : u.price < n*d) : Hom G (2*n) true := OneWindow.certificate (assemble u) hd

def Input (m : ℕ) (G : ℝ → ℝ) (n : ℕ) (d L ρ : ℝ) : Prop :=
  ∃ (g : Geometry (Fin m)) (r C c T ε : ℝ) (a b : ℕ → ℂ)
     (u : Ingredients g G n d r C c T ε a b), u.price ≤ L*exp (-(n*ρ/L))
theorem refinedLaw {p M w : ℝ} (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ L : ℝ, 0 < τ ∧ 1 ≤ L ∧ ∀ B : ℝ, L ≤ B →
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    Input m (angular Y d) (target P.rho d B) d B P.rho →
    degreeBounds F H P.rho d B := by
  obtain ⟨τ,L,pt,pl,h⟩ := OneWindow.conditionalLaw m pp pm pw
  refine ⟨τ,L,pt,pl,?_⟩
  rintro B lb P Y matchY sm d pd dd F H rot ⟨g,r,C,c,T,ε,a,b,u,hp⟩
  exact h B lb P Y matchY sm d pd dd F H rot ⟨g,r,C,c,T,ε,a,b,assemble u,hp⟩
end Pulse
