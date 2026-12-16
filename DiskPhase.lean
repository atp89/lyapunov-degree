module

public import SpeedCeiling

@[expose] public section

open Real OneWindow Collision Metric Set Finset
open Balanced (Geometry)
noncomputable section
namespace Soft
def dv (Y : ℂ → ℂ) (s : ℝ) := DegreeLaw.D Y s
def realPhase (n : ℕ) (Y : ℂ → ℂ) (s : ℝ) :=
  circle s ^ n * circle (Y (circle s)).im
def amp (Y : ℂ → ℂ) (t : ℝ) := Real.exp (-(Y (circle (2*t))).re)
def analyticZ (Y : ℂ → ℂ) (t : ℝ) := Complex.exp (-Y (diskArg t))
theorem circleD (s : ℝ) : HasDerivAt circle (circle s * Complex.I) s := by
  simpa [circle] using! (((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).cexp)
theorem phasePer (n : ℕ) (Y : ℂ → ℂ) : Function.Periodic (realPhase n Y) (2*π) := by
  intro s
  have p : circle (s+2*π) = circle s := by
    unfold circle;push_cast;rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold realPhase;rw [p]
theorem phaseUnit (n : ℕ) (Y : ℂ → ℂ) (s : ℝ) : ‖realPhase n Y s‖ = 1 := by
  simp [realPhase,norm_pow,circle_unit]
variable {Y U : ℂ → ℂ} {n : ℕ} {d tax : ℝ} {gain G : ℝ → ℝ}
def Disk (Y : ℂ → ℂ) := ∀ z ∈ closedBall (0:ℂ) 1, DifferentiableAt ℂ Y z
theorem diskDerivative (h : Disk Y) (s : ℝ) :
    HasDerivAt (fun x => Y (circle x)) (dv Y s*Complex.I) s := by
  have a := (h (circle s) (by rw [mem_closedBall,dist_zero_right,circle_unit])).hasDerivAt.comp s (circleD s)
  rw [show deriv Y (circle s)*(circle s*Complex.I) = dv Y s*Complex.I by
    change _ = circle s*deriv Y (circle s)*Complex.I;ring] at a
  exact a
theorem phaseD (h : Disk Y) (speed : ∀ s : ℝ, U s = ((n:ℝ)+(dv Y s).re:ℝ)) (s : ℝ) :
    HasDerivAt (realPhase n Y) (Complex.I*U s*realPhase n Y s) s := by
  have b := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (diskDerivative h s)
  change HasDerivAt (fun x => (Y (circle x)).im) (dv Y s*Complex.I).im s at b
  rw [Complex.mul_I_im] at b
  have d1 : HasDerivAt (fun x => circle x ^ n) (n*(circle s ^ n)*Complex.I) s := by
    have d := (((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).const_mul (n:ℂ)).cexp
    simp only [Complex.exp_nat_mul,Complex.ofReal_one,one_mul] at d
    convert d using 1 <;> first | rfl | unfold circle;ring
  have d2 := (circleD (Y (circle s)).im).scomp s b
  convert d1.mul d2 using 1
  · rfl
  unfold realPhase;rw [speed,Complex.real_smul,Function.comp_apply];push_cast;ring
theorem amplitudeD (h : Disk Y)
    (drift : ∀ t, (dv Y (2*t)).im = tax-n*d-gain t-n*G t) (t : ℝ) :
    HasDerivAt (amp Y) (2*(tax-n*d-gain t-n*G t)*amp Y t) t := by
  have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (2*t) (diskDerivative h (2*t))
  change HasDerivAt (fun x => (Y (circle x)).re) (dv Y (2*t)*Complex.I).re (2*t) at b
  rw [Complex.mul_I_re,drift] at b
  have c := b.neg.exp.comp t ((hasDerivAt_id' t).const_mul 2)
  convert c using 1
  · rfl
  simp only [Pi.neg_apply,amp];ring
theorem identity (Y U : ℂ → ℂ) (n : ℕ) (t : ℝ) :
    analyticZ Y t * restrict (extend (realPhase n Y) U) t = diskArg t ^ n * amp Y t := by
  unfold analyticZ restrict amp
  rw [realEq,realPhase,Pulse.arg_eq,Complex.ofReal_exp,mul_left_comm]
  congr 1
  unfold circle;rw [←Complex.exp_add];congr 1
  generalize Y _ = z
  push_cast
  linear_combination (Complex.re_add_im z)
theorem boundaryAnalytic (h : Disk Y) : AnalyticTrace (analyticZ Y) := by
  have d : DifferentiableOn ℂ (fun z => Complex.exp (-Y z)) (closedBall 0 1) :=
    fun z hz => (h z hz).neg.cexp.differentiableWithinAt
  exact ⟨_,d.diffContOnCl_ball (Set.Subset.refl _),fun _ => rfl⟩
end Soft
