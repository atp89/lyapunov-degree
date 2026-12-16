module

public import UniversalLower
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

open Real Collision Metric
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
def mode (z : ℂ) := Complex.exp (z*Complex.I)
def D (Y : ℂ → ℂ) (z : ℂ) := mode z * deriv Y (mode z)
def angular (Y : ℂ → ℂ) (d t : ℝ) := -(D Y ((2*t:ℝ):ℂ)).im-d
def profile (Y : ℂ → ℂ) (z : ℂ) := 1+(D Y z+conj (D Y (conj z)))/2
variable {m : ℕ} {p M w e L d : ℝ} {P : Profile m p M} {Y : ℂ → ℂ}
/-- A single analytic disk generator. Its angular drift and factored
profile are linked by the real and imaginary parts of the same symbol. -/
structure Generator (P : Profile m p M) (w : ℝ) (Y : ℂ → ℂ) where
  pw : 0 < w
  analytic : AnalyticOnNhd ℂ Y (closedBall 0 (exp w))
  Z : ℂ → ℂ
  realZ : ∀ x : ℝ, Z x = P.A x
  cap : ∀ z : ℂ, |z.im| ≤ w → ‖Z z‖ ≤ M
  fac : ∀ z : ℂ, |z.im| ≤ w →
    profile Y z = Z z * ∏ j, factor (P.b j) (z-P.a j)
def H (Y : ℂ → ℂ) (z : ℂ) := z*Complex.I+(Y (mode z)-conj (Y (mode (conj z))))/2
def qfun (Y : ℂ → ℂ) (t : ℝ) := exp (-(Y (mode ((2*t:ℝ):ℂ))).re)
def disk (Y : ℂ → ℂ) (z : ℂ) := Complex.exp (Y (z^2))
theorem circle_mode (t : ℝ) : mode ((2*t:ℝ):ℂ) = circle t^2 := by
  unfold mode circle
  rw [sq,←Complex.exp_add];push_cast;ring_nf
theorem refH (Y : ℂ → ℂ) (z : ℂ) : (H Y (conj z)).re = -(H Y z).re := by
  simp [H];ring
theorem edge (Y : ℂ → ℂ) (t : ℝ) :
    Complex.exp (H Y ((2*t:ℝ):ℂ)) = phase 2 (qfun Y) (disk Y) t := by
  let z := Y (mode ((2*t:ℝ):ℂ))
  have a : (z-conj z)/2 = (↑(-z.re):ℂ)+z := by
    have := Complex.add_conj z
    push_cast at this ⊢;linear_combination -1/2*this
  unfold H
  rw [Complex.conj_ofReal,Complex.exp_add,a,Complex.exp_add]
  unfold phase disk qfun
  rw [Complex.ofReal_exp,←circle_mode]
  change mode _ * (_ * _) = _
  rw [mul_assoc]
namespace Generator
variable (F : Generator P w Y)
include F
theorem on_disk (z : ℂ) (h : |z.im| ≤ w) :
    mode z ∈ closedBall (0:ℂ) (exp w) := by
  rw [mem_closedBall,dist_zero_right,mode,Complex.norm_exp,Complex.mul_I_re,exp_le_exp]
  exact (neg_le_abs _).trans h
theorem derive (z : ℂ) (h : |z.im| ≤ w) :
    HasDerivAt (Y ∘ mode) (D Y z * Complex.I) z := by
  have g : HasDerivAt mode (mode z*Complex.I) z := by
    have u := ((hasDerivAt_id' z).mul_const Complex.I).cexp
    rw [one_mul] at u;exact u
  have u := ((F.analytic _ (F.on_disk z h)).differentiableAt.hasDerivAt.comp z g)
  rw [show deriv Y (mode z)*(mode z*Complex.I)=D Y z*Complex.I by unfold D;ring] at u
  exact u
def strip : StripPhase P w where
  pw := F.pw
  h := H Y
  Z := F.Z
  realZ := F.realZ
  cap := F.cap
  refl := fun z _ => refH Y z
  der := by
    intro z hz
    rw [←F.fac z hz]
    have a := (F.derive (conj z) (by rwa [Complex.conj_im,abs_neg])).conj_conj
    rw [starRingEnd_self_apply,map_mul,Complex.conj_I] at a
    have v := ((hasDerivAt_id' z).mul_const Complex.I).add (((F.derive z hz).sub a).div_const 2)
    rw [show 1*Complex.I+(D Y z * Complex.I-conj (D Y (conj z)) * -Complex.I)/2 =
      Complex.I * profile Y z by unfold profile;ring] at v
    exact v

theorem floor (d : ℝ) : ∃ l, ∀ t, l ≤ angular Y d t := by
  have co : ContinuousOn (fun z : ℂ => -(z*deriv Y z).im-d) (closedBall 0 (exp w)) :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_id.mul F.analytic.deriv.continuousOn)).neg.sub continuousOn_const
  obtain ⟨l,h⟩ := (isCompact_closedBall (0:ℂ) (exp w)).bddBelow_image co
  exact ⟨l,fun t => h ⟨_,F.on_disk ((2*t:ℝ):ℂ) (by simpa using F.pw.le),rfl⟩⟩
end Generator
end DegreeLaw
