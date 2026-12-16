module

public import MassComparison
public import Degree

@[expose] public section

open Real Metric
noncomputable section
namespace Collision
/-- Local geometry and continuation data alone. No polynomial or
certificate is an input to this test. -/
structure Growth (v : ℝ → ℂ) (cost : ℝ) where
  U : Set ℂ
  Z : ℂ → ℂ
  V : ℂ → ℂ
  H : ℂ → ℂ
  point : ℂ
  b : ℝ
  c : ℝ
  p : ℝ
  bound : Bornology.IsBounded U
  coord : DiffContOnCl ℂ Z U
  inside : Set.MapsTo Z U (ball 0 1)
  cont : DiffContOnCl ℂ V U
  mult : DiffContOnCl ℂ H U
  bn : 0 ≤ b
  cn : 0 ≤ c
  pp : 0 < p
  price : (b+c)/p ≤ cost
  sides : ∀ z ∈ frontier U,
    ((∃ t, Z z = circle t ∧ V z = v t) ∧ (H z).re ≤ 1) ∨
    (‖V z‖ + 1 ≤ exp b ∧ (H z).re ≤ 0)
  pt : point ∈ closure U
  gap : 1 + exp (-c) ≤ ‖V point‖
  mass : p ≤ (H point).re

theorem lower_raw {G Q : ℝ → ℝ} {d cost : ℝ} {D : ℕ} {W : ℂ → ℂ}
    (wt : Weight G d D Q W) (g : Growth (phase D Q W) cost)
    (hd : 0 < d) (hp : 0 < D) (h : Hom G D false) :
    exp (-cost) ≤ D*d*(2*π) := by
  obtain ⟨q,A,per,di,sl,mx,an,bd,err⟩ := comparator wt h
  have ab (z) (hz : z ∈ closure g.U) : ‖A (g.Z z)‖ ≤ 1 := by
    apply bd
    have r := g.inside.closure_of_continuousOn g.coord.2 hz
    rwa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] at r
  apply (exp_le_exp.mpr (neg_le_neg g.price)).trans
  refine transfer q _ _ (by positivity) (by positivity) per di sl mx g.bound
    (g.V - A ∘ g.Z) g.H (g.cont.sub (an.comp g.coord g.inside)) g.mult
    _ _ _ g.bn g.cn g.pp ?_ g.point g.pt ?_ g.mass
  · intro z hz
    simp only [Pi.sub_apply,Function.comp_apply]
    rcases g.sides z hz with ⟨⟨t,a,b⟩,le⟩|⟨u,le⟩
    · left
      exact ⟨⟨t,by rw [a,b,err]⟩,le⟩
    · right
      exact ⟨(norm_sub_le _ _).trans ((add_le_add le_rfl
        (ab z (frontier_subset_closure hz))).trans u),le⟩
  · simp only [Pi.sub_apply,Function.comp_apply]
    exact le_trans (by linarith [g.gap,ab _ g.pt]) (norm_sub_norm_le _ _)

theorem growth_lower {G Q : ℝ → ℝ} {s d C B : ℝ} {n : ℕ} {W : ℂ → ℂ}
    (wt : Weight G d (2*n) Q W) (g : Growth (phase (2*n) Q W) (C + C*(n*s)))
    (hs : 0 ≤ s) (hd : 0 < d) (hp : 0 < n) (hb : C ≤ B) (big : 4*π*exp C ≤ B)
    (h : Hom G (2*n) false) : exp (-(B*(n*s))) / B ≤ n*d := by
  have a := lower_raw wt g hd (by omega) h
  have pb : 0 < B := lt_of_lt_of_le (by positivity) big
  rw [div_le_iff₀ pb]
  apply le_trans _ (mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (n:ℝ)*d))
  apply le_trans (b := exp (-(C+C*(n*s))) * exp C)
  · rw [←exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)*s by positivity)]
  · push_cast at a
    linarith only [mul_le_mul_of_nonneg_right a (exp_pos C).le]
end Collision
