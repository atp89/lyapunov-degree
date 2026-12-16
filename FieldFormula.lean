module

public import StripChoice

@[expose] public section

open Real Collision Metric Finset DegreeLaw
open Balanced (L Geometry chord)
noncomputable section
namespace Soft
variable {m : ℕ} {p M w K gap q e l γ : ℝ} {n : ℕ} {P : Profile m p M} {Y : ℂ → ℂ}
theorem centerArg (s u : ℝ) :
    ((DegreeLaw.center s:ℝ):ℂ)+(u:ℂ)*Complex.I = lift s u+(wind s:ℂ)*(2*π) := by
  unfold lift DegreeLaw.center;push_cast;ring
theorem factorArg (s a u b : ℝ) :
    factor b (lift s u-a) = Ordered.zB b (DegreeLaw.center (s-a)) u := by
  rw [Ordered.zB,centerArg,Complex.cos_add_int_mul_two_pi,factor]
  rw [show lift s u-a=lift (s-a) u by unfold lift;push_cast;ring];ring
theorem kernelArg (s a h u r : ℝ) :
    kernel r (lift s u-a+h) = Ordered.zK r (DegreeLaw.center (s-a+h)) u := by
  rw [kernel,Ordered.zK,Balanced.displaced,centerArg,Complex.cos_add_int_mul_two_pi,Complex.sin_add_int_mul_two_pi]
  rw [show lift s u-a+h=lift (s-a+h) u by unfold lift;push_cast;ring]
namespace Sites
variable (u : Sites P K n)
def speed (Y : ℂ → ℂ) (q l γ : ℝ) :=
  fieldSpeed Y P.a u.h u.r q (spend n K P.rho l γ) n
theorem formula (F : Match P w Y) (pw : 0 < w) (s y : ℝ) (hy : |y| ≤ w/2) (q l γ : ℝ) :
    u.speed Y q l γ (lift s y) =
    (u.g.n:ℂ)*(u.frame s).complexU (x P s) (F.Z (lift s y)) q (fade u.g.n K P.rho l γ) y := by
  have yb : |(lift s y).im| ≤ w/2 := by simpa [lift] using hy
  rw [speed,fieldSpeed,F.identity pw _ yb,Match.model,Ordered.Frame.complexU]
  have z (i : Fin m) : (u.frame s).r i = u.r i := rfl
  simp only [factorArg,kernelArg,z,x,frame,g,spend,Ordered.Frame.r,r]
  have N : (n:ℂ) ≠ 0 := by have h := u.pn;exact_mod_cast h.ne'
  push_cast; field_simp
  <;> ring
theorem smallRadius (t : Tune m p M w gap q l e) (b : ∀ i,u.h i ≤ q^m*q*gap) :
    Narrow u.g e := by
  refine ⟨?_,t.pe,t.short,t.cap⟩
  intro i
  have pg := t.pg
  have a := mul_le_of_le_one_left pg.le
    ((mul_le_of_le_one_left t.pq.le (pow_le_one₀ t.pq.le t.oq (n:=m))).trans t.oq)
  exact max_le (by linarith [b i,t.mg]) (P.bo i)
theorem siteBound (h : Narrow u.g e) (s : ℝ) : u.g.D s ≤ 1+π := by
  change u.g.r (u.g.j s) + DegreeLaw.arc s (P.a (u.g.j s)) ≤ 1+π
  exact add_le_add (h.hr _) (principal _)
def orderedData (t : Tune m p M w gap q l e) (F : Match P w Y)
    (place : Placement P gap) (b : ∀ i,u.h i ≤ q^m*q*gap) (pg : 0 ≤ γ) :
    Data u.g e p q l (u.speed Y q l γ) := by
  have nn := u.smallRadius t b
  have upper (s) := mul_le_mul_of_nonneg_left (u.siteBound nn s) t.pe.le
  exact {
    f := u.frame
    x := x P
    sx := fun _ _ => rfl
    link := fun _ _ => rfl
    gap := gap
    cut := fun s => u.cut s place t.pg t.mg t.pq t.oq t.budget b
    pa := t.pp
    A := P.A
    ha := P.ap
    pl := t.pl
    budget := t.cost
    pe := t.pe
    se := t.se
    tiny := t.tiny
    cap := fun s => by linarith [upper s,t.cap]
    M := capM M w
    Z := fun s y => F.Z (lift s y)
    pz := fun s y hy => (stripError F t.pm t.pw t.pe t.strip s y hy.1 (hy.2.trans (upper s))).1
    pm := by have := t.pm;have := t.pw;unfold capM;positivity
    az := fun s y hy => (stripError F t.pm t.pw t.pe t.strip s y hy.1 (hy.2.trans (upper s))).2
    room := t.loss
    K := K
    rho := P.rho
    gamma := γ
    pg := pg
    massEq := fun _ => rfl
    least := fun _ i => P.least i
    formula := fun s y hy => u.formula F t.pw s y
      (by rw [abs_of_nonneg hy.1];linarith [t.strip,hy.2,upper s]) q l γ }
end Sites
end Soft
