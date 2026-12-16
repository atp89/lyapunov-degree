module

public import SiteGeometry

@[expose] public section

open Real Collision Metric Finset DegreeLaw
open Balanced (L Geometry chord)
noncomputable section
namespace Soft
variable {m : ℕ} {p M w K n gap q e : ℝ} {P : Profile m p M} {Y : ℂ → ℂ}
def capM (M w : ℝ) := M+M/(w/4)*(1+π)
theorem stripError (F : Match P w Y) (pm : 0 < M) (pw : 0 < w) (pe : 0 < e)
    (tiny : 2*e*(1+π) ≤ w) (s y : ℝ) (py : 0 ≤ y) (le : y ≤ e*(1+π)) :
    ‖F.Z (lift s y)‖ ≤ capM M w ∧ ‖F.Z (lift s y) - (P.A s:ℂ)‖ ≤ capM M w*e := by
  have v (z : ℂ) (h : z ∈ closedBall (s:ℂ) (w/2)) : |z.im| ≤ w/2 := by
    have := (Complex.abs_im_le_norm (z-(s:ℂ))).trans (mem_closedBall_iff_norm.mp h)
    simpa using this
  have b (z : ℂ) (hz : z ∈ closedBall (s:ℂ) (w/2)) : ‖deriv F.Z z‖ ≤ M/(w/4) := by
    have hh (t : ℂ) (ht : t ∈ closedBall z (w/4)) : |t.im| < w := by
      have u := (Complex.abs_im_le_norm (t-z)).trans (mem_closedBall_iff_norm.mp ht)
      rw [Complex.sub_im,abs_le] at u
      rw [abs_lt];constructor <;> linarith [abs_le.mp (v z hz)]
    have d : DifferentiableOn ℂ F.Z (closedBall z (w/4)) := fun t ht => (F.hol t (hh t ht)).differentiableWithinAt
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (d.diffContOnCl_ball (Set.Subset.refl _))
      (fun t ht => F.cap t (hh t (sphere_subset_closedBall ht)).le)
  have dy : ‖lift s y-s‖=y := by
    rw [lift,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg py]
  have z : lift s y ∈ closedBall (s:ℂ) (w/2) := mem_closedBall_iff_norm.mpr (by rw [dy];linarith)
  have f := Convex.norm_image_sub_le_of_norm_deriv_le (f:=F.Z)
    (fun z hz => F.hol z (by linarith [v z hz])) b (convex_closedBall (s:ℂ) (w/2))
    (mem_closedBall_self (by positivity)) z
  rw [dy,F.realZ] at f
  unfold capM
  exact ⟨(F.cap _ (by linarith [v _ z])).trans (le_add_of_nonneg_right (by positivity)),
    by linarith only [f,mul_le_mul_of_nonneg_left le (show 0 ≤ M/(w/4) by positivity),mul_pos pm pe]⟩
structure Tune (m : ℕ) (p M w gap q l e : ℝ) : Prop where
  pp : 0 < p
  pm : 0 < M
  pw : 0 < w
  pg : 0 < gap
  mg : gap ≤ 1/4
  pq : 0 < q
  oq : q ≤ 1
  budget : (m:ℝ)*(q*(2*Ordered.C)) ≤ 1/32
  pl : 0 < l
  cost : l*(m*(Ordered.C*4^m)) ≤ p/(2*(9*Ordered.J)^m)
  pe : 0 < e
  se : 2*e ≤ 1
  tiny : 24*e*L ≤ 1
  loss : Ordered.Frame.loss m (capM M w) l * e ≤ Ordered.floorK m p q l/2
  strip : 2*e*(1+π) ≤ w
  short : Soft.short m (tolerance e)
  cap : 2*e*(1+π) ≤ 1
  poles : 64*L*e^2 ≤ 1
theorem tune (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) (pg : 0 < gap) (mg : gap ≤ 1/4) :
    ∃ q l e : ℝ, Tune m p M w gap q l e := by
  obtain ⟨q,l,H,pq,oq,b,pl,c,_⟩ := Ordered.choices m pp pg
  obtain ⟨x,px,hx⟩ := Ordered.Frame.width (m:=m) pp pq pl
    (show 0 ≤ capM M w by unfold capM;positivity)
  obtain ⟨y,py,hy⟩ := width m
  let e := min x (min y (w/(2*(1+π))))
  have pe : 0 < e := by unfold e;positivity
  have le : e ≤ x ∧ e ≤ y ∧ e ≤ w/(2*(1+π)) := by
    have h : e ≤ min x (min y (w/(2*(1+π)))) := le_rfl
    simpa only [le_min_iff] using h
  obtain ⟨s,t,u⟩ := hx e pe le.1
  obtain ⟨f,g⟩ := hy e pe le.2.1
  have a : 1 ≤ L := by unfold L; nlinarith [sq_nonneg π]
  have se : 64*L*e^2 ≤ 1 := by
    have eq : e ≤ 1/24 := by nlinarith [mul_le_mul_of_nonneg_left a pe.le]
    nlinarith [mul_le_mul_of_nonneg_right t pe.le]
  exact ⟨q,l,e,pp,pm,pw,pg,mg,pq,oq,b,pl,c,pe,s,t,u,
    by linarith [(le_div_iff₀ (by positivity : 0 < 2*(1+π))).mp le.2.2],f,g,se⟩
end Soft
