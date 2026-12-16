module

public import FieldSpeed

@[expose] public section

open Real Collision Metric Finset DegreeLaw
open Balanced (L Geometry chord)
noncomputable section
namespace Soft
variable {m : ℕ} {p M w K n gap q : ℝ} {P : Profile m p M}
theorem distancePeriod (x y : ℝ) : DegreeLaw.arc (x+2*π) y = DegreeLaw.arc x y := by
  apply le_antisymm
  · have u := shortest (x+2*π-y) (wind (x-y)-1)
    rw [Int.cast_sub,Int.cast_one,show x+2*π-y+((wind (x-y):ℝ)-1)*(2*π)=DegreeLaw.center (x-y) by unfold DegreeLaw.center;ring] at u
    exact u
  · have u := shortest (x-y) (wind (x+2*π-y)+1)
    rw [Int.cast_add,Int.cast_one,show x-y+((wind (x+2*π-y):ℝ)+1)*(2*π)=DegreeLaw.center (x+2*π-y) by unfold DegreeLaw.center;ring] at u
    exact u
theorem circular {r : ℝ} (pr : 0 < r) (a : ℝ) : Balanced.Circular r (fun x => r+DegreeLaw.arc x a) := by
  refine ⟨pr,continuous_const.add ?_,fun x => le_add_of_nonneg_right (arc_nn _ _),
    fun x => by rw [distancePeriod],a,?_⟩
  · apply Metric.continuous_iff.mpr
    intro x ε pe
    refine ⟨ε,pe,?_⟩
    intro y hy;rw [Real.dist_eq] at *
    exact ((arc_lip y x a).trans (arc_le y x)).trans_lt hy
  intro x hx
  have b : |x+a-a| ≤ π := by rw [add_sub_cancel_right];exact abs_le.mpr hx
  rw [arc_short b,add_sub_cancel_right]
structure Placement (P : Profile m p M) (gap : ℝ) : Prop where
  span : ∀ j i : Fin m,j < i → P.a i-P.a j ≤ 2*π-2*gap
  metric : ∀ j i : Fin m,j < i → DegreeLaw.arc (P.a j) (P.a i) = min (P.a i-P.a j) (2*π-(P.a i-P.a j))
structure Sites (P : Profile m p M) (K n : ℝ) where
  h : Fin m → ℝ
  pn : 0 < n
  pk : 1 ≤ K
  ph : ∀ i, 0 < h i
  eq : ∀ i, mass (h i) (P.off i) = K/n
namespace Sites
variable (u : Sites P K n)
def r (i : Fin m) := max (u.h i) (P.b i)
theorem rp (i) : 0 < u.r i := (u.ph i).trans_le (le_max_left _ _)
def g : Geometry (Fin m) where
  n := n
  r := u.r
  d s i := u.r i + DegreeLaw.arc s (P.a i)
  b := P.b
  a i j := DegreeLaw.arc (P.a i) (P.a j)
  j s := Classical.choose (exists_min_image univ (fun i => u.r i+DegreeLaw.arc s (P.a i))
    ⟨P.index,mem_univ _⟩)
  pn := u.pn
  circ i := circular (u.rp i) _
  bn := P.bn
  br i := le_max_right _ _
  nn i j := arc_nn _ _
  tri s i j := by
    rw [add_sub_cancel_left,add_sub_cancel_left,arc_symm s (P.a i)]
    exact arc_tri _ _ _
  near s i := (Classical.choose_spec (exists_min_image univ (fun i => u.r i+DegreeLaw.arc s (P.a i))
    ⟨P.index,mem_univ _⟩)).2 i (mem_univ _)
theorem masses (i) : max K (n*P.rho) ≤ u.g.mass i := by
  have p := u.pn
  have mono {x : ℝ} (px : 0 ≤ x) (le : x ≤ u.r i) : mass x (P.off i) ≤ mass (u.r i) (P.off i) := by
    rcases le.eq_or_lt with rfl|b
    · exact le_rfl
    · exact (mass_strict (P.off_nn i) px b).le
  have eq : u.g.mass i = n*mass (u.r i) (P.off i) := by
    unfold Geometry.mass Geometry.F mass Profile.off; simp only [g,add_assoc,mul_assoc]
  rw [eq]
  refine max_le ?_ (mul_le_mul_of_nonneg_left ((P.least i).trans
    (mono (P.bn i) (le_max_right _ _))) p.le)
  have f := mono (u.ph i).le (le_max_left _ _)
  rw [u.eq] at f
  rw [mul_comm n];exact (div_le_iff₀ p).mp f
def frame (s : ℝ) : Ordered.Frame m where
  b := P.b
  h := u.h
  s i := DegreeLaw.arc s (P.a i)
  y i := DegreeLaw.center (s-P.a i+u.h i)
  a i j := DegreeLaw.arc (P.a i) (P.a j)
  t := K/n
  pt := div_pos (zero_lt_one.trans_le u.pk) u.pn
  bn := P.bn
  bo := P.bo
  hp := u.ph
  sn i := arc_nn _ _
  sp i := principal _
  yp i := principal _
  an i j := arc_nn _ _
  tr i j k := arc_tri _ _ _
  ts i j := arc_tri _ _ _
  ta i j := by rw [arc_symm s (P.a i)];exact arc_tri _ _ _
  ty i := by
    have d := arc_tri s (P.a i-u.h i) (P.a i)
    have b := arc_le (P.a i-u.h i) (P.a i)
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (u.ph i)] at b
    apply d.trans
    unfold DegreeLaw.arc at *
    rw [show s-(P.a i-u.h i)=s-P.a i+u.h i by ring]
    exact add_le_add le_rfl b
  eq := u.eq
def x (P : Profile m p M) (s : ℝ) (i : Fin m) := DegreeLaw.center (s-P.a i)
theorem cut (s : ℝ) (place : Placement P gap) (pg : 0 < gap) (mg : gap ≤ 1/4) (pq : 0 < q)
    (oq : q ≤ 1) (budget : (m:ℝ)*(q*(2*Ordered.C)) ≤ 1/32)
    (small : ∀ i, u.h i ≤ q^m*q*gap) : (u.frame s).Cut q gap := by
  apply (u.frame s).from_lifts (x P s) P.a (fun _ => rfl) place.span place.metric _ pg mg pq oq budget small
  intro j i
  refine ⟨wind (s-P.a j+u.h j) - wind (s-P.a i),?_⟩
  simp only [frame,x,DegreeLaw.center,Int.cast_sub];ring
end Sites
end Soft
