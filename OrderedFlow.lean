module

public import FadeMass
public import SoftLaw

@[expose] public section

open Ordered Balanced Real Set
noncomputable section
namespace Soft
variable {m : ℕ} {G : Geometry (Fin m)} {e a q l : ℝ} {U : ℂ → ℂ}
structure Data (G : Geometry (Fin m)) (e a q l : ℝ) (U : ℂ → ℂ) where
  f : ℝ → Ordered.Frame m
  x : ℝ → Fin m → ℝ
  sx : ∀ t i, (f t).s i = |x t i|
  link : ∀ t i, G.d t i = (f t).d i
  gap : ℝ
  cut : ∀ t, (f t).Cut q gap
  pa : 0 < a
  A : ℝ → ℝ
  ha : ∀ t, a ≤ A t
  pl : 0 < l
  budget : l*(m*(Ordered.C*4^m)) ≤ a/(2*(9*Ordered.J)^m)
  pe : 0 < e
  se : 2*e ≤ 1
  tiny : 24*e*Balanced.L ≤ 1
  cap : ∀ t, e*G.D t ≤ 1
  M : ℝ
  Z : ℝ → ℝ → ℂ
  pz : ∀ t y, y ∈ Icc 0 (e*G.D t) → ‖Z t y‖ ≤ M
  pm : 0 ≤ M
  az : ∀ t y, y ∈ Icc 0 (e*G.D t) → ‖Z t y-(A t:ℂ)‖ ≤ M*e
  room : Ordered.Frame.loss m M l * e ≤ floorK m a q l/2
  K : ℝ
  rho : ℝ
  gamma : ℝ
  pg : 0 ≤ gamma
  massEq : ∀ t, (f t).t=K/G.n
  least : ∀ t i, rho ≤ Collision.mass ((f t).b i) (fun j => (f t).a i j+(f t).b j)
  formula : ∀ t y, y ∈ Icc 0 (e*G.D t) →
    U (lift t y) = (G.n:ℂ)*(f t).complexU (x t) (Z t y) q (fade G.n K rho l gamma) y
def baseRate (m : ℕ) (a q l : ℝ) := floorK m a q l/(2*4^m)
theorem lower (u : Data G e a q l U) (t y : ℝ) (hy : y ∈ Icc 0 (e*G.D t)) :
    baseRate m a q l * G.Y t ≤ (U (lift t y)).re * G.D t := by
  have sm (i) : |y| ≤ e*(u.f t).d i := by
    rw [abs_of_nonneg hy.1,←u.link]
    exact hy.2.trans (mul_le_mul_of_nonneg_left (G.near t i) u.pe.le)
  have hy' : |y| ≤ 1 := by rw [abs_of_nonneg hy.1];exact hy.2.trans (u.cap t)
  have fl := (u.f t).fading _ (u.sx t) (u.cut t) u.pa (u.ha t) u.pl u.budget u.pe u.se
    u.tiny hy' sm _ (u.pz t y hy) u.pm (u.az t y hy) u.room
    (fadeRange u.pl u.pg).1 (fadeRange u.pl u.pg).2 (active _ G.pn (u.massEq t) (u.least t))
  have z := (u.f t).speed G.pn (OneWindow.posD G t) (show (0:ℝ)<1 by norm_num) fl
  rw [u.formula t y hy,show baseRate m a q l=2*(1*floorK m a q l/(4*4^m)) by unfold baseRate;ring]
  simp only [Geometry.Y,Fintype.card_fin,u.link]
  simpa only [one_mul,Ordered.Frame.S] using z
theorem fromOrdered (u : Data G e a q l U) {v : ℝ → ℂ}
    (hv : Function.Periodic v (2*π)) (unit : ∀ t, ‖v t‖=1)
    (realODE : ∀ s : ℝ, HasDerivAt v (Complex.I*U s*v s) s)
    (hU : Local G e U) : Phase G e (baseRate m a q l) (extend v U) U :=
  continuation u.pe (div_pos (floorK_pos u.pa (u.cut 0).pq u.pl) (by positivity))
    hv unit realODE hU (lower u)
end Soft
