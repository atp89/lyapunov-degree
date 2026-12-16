module

public import KernelDisk

@[expose] public section

open Real Collision Metric Finset DegreeLaw
open Balanced (L Geometry chord)
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {a h r : Fin m → ℝ} {e w p M : ℝ} {g : Geometry (Fin m)} {Y : ℂ → ℂ}
  {P : Profile m p M}
def fieldSpeed (Y : ℂ → ℂ) (a h r : Fin m → ℝ) (q k : ℝ) (n : ℕ) (z : ℂ) :=
  (n:ℂ)*profile Y z+(k:ℂ)*∑ i, (q:ℂ)^i.val * kernel (r i) (z-a i+h i)
theorem fieldPer (Y : ℂ → ℂ) (a h r : Fin m → ℝ) (q k : ℝ) (n : ℕ) :
    Function.Periodic (fieldSpeed Y a h r q k n) ((2*π:ℝ):ℂ) := by
  intro z
  have pm (x : ℂ) : DegreeLaw.D Y (x+((2*π:ℝ):ℂ)) = DegreeLaw.D Y x := by
    have u : mode (x+((2*π:ℝ):ℂ)) = mode x := toneP x
    unfold DegreeLaw.D;rw [u]
  have f (i : Fin m) : kernel (r i) (z+((2*π:ℝ):ℂ)-a i+h i) =
      kernel (r i) (z-a i+h i) := by
    rw [show z+((2*π:ℝ):ℂ)-a i+h i = z-a i+h i+2*π by push_cast;ring]
    unfold kernel;rw [Complex.sin_add_two_pi,Complex.cos_add_two_pi]
  simp only [fieldSpeed,profile,map_add,Complex.conj_ofReal,pm,f]
theorem fieldLocal (F : Match P w Y) (q k : ℝ) (n : ℕ)
    (link : ∀ s i,g.d s i = g.r i+DegreeLaw.arc s (a i))
    (ph : ∀ i,0 ≤ h i) (le : ∀ i,h i ≤ g.r i) (narrow : Narrow g e)
    (strip : 2*e*(1+π) ≤ w) (tiny : 64*L*e^2 ≤ 1) :
    Local g e (fieldSpeed Y a h g.r q k n) := by
  refine ⟨fieldPer _ _ _ _ _ _ _,?_⟩
  intro s z hz
  have ep := narrow.pe
  have bound : 2*e*g.D s ≤ w := by
    apply le_trans _ strip
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Geometry.D;rw [link];exact add_le_add (narrow.hr _) (DegreeLaw.principal _)
  rw [mem_ball,dist_eq_norm] at hz
  have st : |z.im| ≤ w := by
    have t := (Complex.abs_im_le_norm (z-(s:ℂ))).trans (hz.le.trans bound)
    simpa using t
  apply DifferentiableAt.differentiableWithinAt
  unfold fieldSpeed;apply DifferentiableAt.add ((F.cont z st).const_mul _)
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.const_mul
  have low := reachPole ((g.circ i).pos) (ph i) (le i) (OneWindow.posD g s)
    (show g.D s ≤ g.r i+DegreeLaw.arc s (a i) by rw [←link];exact g.near s i)
  have f := kernelOK (z:=z-a i+h i) ((g.circ i).pos) (OneWindow.posD g s) low
    (by rw [show z-a i+h i-((s-a i+h i:ℝ):ℂ)=z-s by push_cast;ring];exact hz) (distanceCap narrow s) tiny
  exact f.comp z (show DifferentiableAt ℂ (fun u : ℂ => u-a i+h i) z by fun_prop)
theorem fieldValue (pr : ∀ i,0 < r i) (hy : Disk Y) (q k : ℝ) (n : ℕ) (s : ℝ) :
    fieldSpeed Y a h r q k n s = ((n:ℝ)+(dv (modY a h r q k n Y) s).re:ℝ) := by
  have pp : profile Y s = 1+((dv Y s).re:ℂ) := by
    rw [profile,Complex.conj_ofReal,Complex.add_conj];unfold dv;push_cast;ring
  have kv (i : Fin m) : kernel (r i) ((s:ℂ)-a i+h i) = (Ordered.K (r i) (s-a i+h i):ℂ) := by
    simp [kernel,Ordered.K,chord]
  rw [fieldSpeed,pp,(coordinates a h r q k n pr hy s).1]
  simp only [kv,corr];push_cast;ring
end Soft
