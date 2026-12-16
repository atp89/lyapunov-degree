module

public import CollisionLaw

@[expose] public section

open Real Collision Metric Finset DegreeLaw DegreeLaw.Pair
noncomputable section
set_option maxHeartbeats 1500000
namespace Soft.Example
def rotation (x y : ℝ) := (x^2+y^2)^2
def radial (a b d x y : ℝ) :=
  -lin a b*(2*x*y)*(x^2+y^2)-2*quad a b*(4*x*y*(x^2-y^2))-d*rotation x y
def fx (a b d x y : ℝ) := radial a b d x y*x-rotation x y*y
def fy (a b d x y : ℝ) := radial a b d x y*y+rotation x y*x
theorem polar (a b d : ℝ) : Rotates (fx a b d) (fy a b d) (angular (Y a b) d) := by
  rw [angular_eq]
  intro t r hr
  have p : (r*cos t)^2+(r*sin t)^2=r^2 := by
    linear_combination r^2*(sin_sq_add_cos_sq t)
  have w : rotation (r*cos t) (r*sin t)=r^4 := by unfold rotation;rw [p];ring
  have trig : sin (4*t)=4*sin t*cos t*(cos t^2-sin t^2) := by
    rw [show 4*t = 2*(2*t) by ring,sin_two_mul,sin_two_mul,cos_two_mul']
    ring
  have g : radial a b d (r*cos t) (r*sin t)=r^4*DegreeLaw.Pair.drift a b d t := by
    unfold radial DegreeLaw.Pair.drift;rw [p,w,trig,sin_two_mul];ring
  refine ⟨r^4,by positivity,?_⟩
  unfold fx fy;rw [g,w];constructor <;> ring
theorem pairLaw :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧ ∀ a b, 0 ≤ b → b ≤ 1 → DegreeLaw.Pair.size a b ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → degreeBounds (fx a b d) (fy a b d) (DegreeLaw.Pair.size a b) d B := by
  obtain ⟨τ,B,pt,pb,law⟩ := Soft.collisionLaw 2 (by decide)
    (by norm_num : (0:ℝ)<1/6) zero_lt_one zero_lt_one
  refine ⟨τ,B,pt,pb,?_⟩
  intro a b hb ub small d pd dd
  have v := law _ _ (matching a b hb ub)
  rw [exact_size] at v
  exact v small d pd dd _ _ (polar a b d)
theorem merged :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧ ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 16*b^5 ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → degreeBounds (fx 0 b d) (fy 0 b d) (16*b^5) d B := by
  obtain ⟨τ,B,pt,pb,law⟩ := pairLaw
  refine ⟨τ,B,pt,pb,?_⟩
  intro b
  rw [show 16*b^5 = DegreeLaw.Pair.size 0 b by unfold DegreeLaw.Pair.size;rw [neg_zero,arc_self];ring]
  exact law 0 b
theorem unlifted :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (a d : ℝ), 0 < d → d ≤ 1 →
    ∃ D : ℕ, PolynomialCert (fx a 0 d) (fy a 0 d) D ∧
      (∀ j, PolynomialCert (fx a 0 d) (fy a 0 d) j → D ≤ j) ∧
      d⁻¹ ≤ B*D ∧ (D:ℝ) ≤ (4*B+4)*d⁻¹ := by
  obtain ⟨τ,B,pt,pb,law⟩ := pairLaw
  refine ⟨B,pb,?_⟩
  intro a d pd dd
  simpa [degreeBounds,DegreeLaw.Pair.size,Collision.scale] using law a 0 le_rfl zero_le_one
    (by simpa [DegreeLaw.Pair.size] using pt.le) d pd dd
end Soft.Example
