module

public import Seam
public import Uniform

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered.Frame
/-- Pointwise version of the speed premise in Balanced.uniform_fourier. -/
theorem fourier_speed {m : ℕ} (f : Frame m) (G : Geometry (Fin m)) (t : ℝ)
    (link : ∀ i, G.d t i = f.d i) (x : Fin m → ℝ) (sx : ∀ i, f.s i = |x i|)
    {q g e u l a A M : ℝ} (pos : Fin m → ℝ)
    (span : ∀ j i, j < i → pos i - pos j ≤ 2*π-2*g)
    (metric : ∀ j i, j < i → f.a j i = min (pos i-pos j) (2*π-(pos i-pos j)))
    (cong : ∀ j i, ∃ k : ℤ, f.y j = x i+(pos i-pos j)+f.h j+2*π*k)
    (pg : 0 < g) (mg : g ≤ 1/4) (pq : 0 < q) (oq : q ≤ 1)
    (budget : (m:ℝ)*(q*(2*C)) ≤ 1/32)
    (small : ∀ i, f.h i ≤ q^m*q*g)
    (pa : 0 < a) (ha : a ≤ A) (pl : 0 < l)
    (cost : l*(m*(C*4^m)) ≤ a/(2*(9*J)^m))
    (pe : 0 < e) (se : 2*e ≤ 1) (tiny : 24*e*L ≤ 1)
    (hu : |u| ≤ 1) (segment : |u| ≤ e*G.D t)
    (Z : ℂ) (pz : ‖Z‖ ≤ M) (pm : 0 ≤ M) (az : ‖Z-(A:ℂ)‖ ≤ M*e)
    (room : loss m M l * e ≤ floorK m a q l/2) :
    2*(e*floorK m a q l/(4*4^m))*G.Y t ≤
      ((G.n:ℂ)*f.complexU x Z q l u).re*(e*G.D t) := by
  have cut := f.from_lifts x pos sx span metric cong pg mg pq oq budget small
  have seg (i) : |u| ≤ e*f.d i := by
    rw [←link i]
    exact segment.trans (mul_le_mul_of_nonneg_left (G.near t i) pe.le)
  have pd : 0 < G.D t := by rw [Geometry.D,link];exact f.dp _
  have floor := f.complex_positive x sx cut pa ha pl cost pe se tiny hu seg Z pz pm az room
  simp only [Geometry.Y,Fintype.card_fin,link]
  exact f.speed G.pn pd pe floor
end Ordered.Frame
