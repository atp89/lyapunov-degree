module

public import Obstruction

public section

open Real Metric Set
noncomputable section
namespace Collision
@[expose] def half : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
theorem half_sides {z : ℂ} (hz : z ∈ frontier half) :
    ‖z‖ ≤ 1 ∧ 0 ≤ z.im ∧ (z.im = 0 ∨ ‖z‖ = 1) := by
  have o : IsOpen ({z : ℂ | ‖z‖ < 1} ∩ {z : ℂ | 0 < z.im}) := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  change IsOpen half at o
  rw [o.frontier_eq] at hz
  have a : closure half ⊆ {w : ℂ | ‖w‖ ≤ 1} :=
    closure_minimal (fun _ hw => hw.1.le) (isClosed_le continuous_norm continuous_const)
  have b : closure half ⊆ {w : ℂ | 0 ≤ w.im} :=
    closure_minimal (fun _ hw => hw.2.le) (isClosed_le continuous_const Complex.continuous_im)
  have u : ‖z‖ ≤ 1 := a hz.1
  have v : 0 ≤ z.im := b hz.1
  refine ⟨u,v,?_⟩
  by_contra! h
  exact hz.2 ⟨u.lt_of_ne h.2, v.lt_of_ne (Ne.symm h.1)⟩

@[expose] def localBarrier (z : ℂ) := 1 - z^2 + 2*z*Complex.I
theorem bre (z : ℂ) : (localBarrier z).re = 1 - ‖z‖^2 + 2*z.im^2 - 2*z.im := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [localBarrier,sq,Complex.mul_re,Complex.mul_im]
  ring

/-- All data refer to one continued logarithm on a fixed half disk.
The complex angle is a+r*z. The logarithm may include an imaginary constant. -/
structure Patch (v : ℝ → ℂ) (L c X : ℝ) where
  a : ℝ
  r : ℝ
  rpos : 0 < r
  f : ℂ → ℂ
  point : ℂ
  analytic : DiffContOnCl ℂ f half
  edge : ∀ t : ℝ, ‖(t:ℂ)‖ ≤ 1 → Complex.exp (f t) = v (a+r*t)
  cap : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (f z).re ≤ L*(1+X)
  near : ‖point‖ ≤ 1/4
  above : 0 < point.im
  grow : exp (-c) ≤ (f point).re

@[expose] def localTest {v : ℝ → ℂ} {L c X : ℝ} (p : Patch v L c X)
    (hl : 0 ≤ L) (hc : 0 ≤ c) (hx : 0 ≤ X) :
    Growth v (4*(1+L+c) + 4*(1+L+c)*X) := by
  let Z := fun z : ℂ => Complex.exp (((p.a:ℂ)+p.r*z)*Complex.I)
  have bd : Bornology.IsBounded half :=
    isBounded_ball.subset (show half ⊆ ball (0:ℂ) 1 from fun z hz => by
      rw [mem_ball,dist_zero_right];exact hz.1)
  have small : ‖p.point‖ < 1 := by linarith [p.near]
  refine ⟨half,Z,fun z => Complex.exp (p.f z),localBarrier,p.point,1+L*(1+X),c,1/4,bd,
    Differentiable.diffContOnCl (by unfold Z; fun_prop),?_,
    ⟨p.analytic.1.cexp,p.analytic.2.cexp⟩,Differentiable.diffContOnCl (by unfold localBarrier; fun_prop),
    by positivity,hc,by norm_num,?_,?_,subset_closure ⟨small,p.above⟩,?_,?_⟩
  · intro z hz
    rw [mem_ball,dist_zero_right]
    simp only [Z,Complex.norm_exp,exp_lt_one_iff,Complex.mul_I_re,Complex.add_im,
      Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,zero_add]
    exact neg_neg_of_pos (mul_pos p.rpos hz.2)
  · nlinarith
  · intro z hz
    obtain ⟨a,b,d⟩ := half_sides hz
    rw [bre]
    rcases d with d|d
    · left
      have ez : (z.re:ℂ) = z := by simpa [d] using Complex.re_add_im z
      refine ⟨⟨p.a+p.r*z.re,?_,?_⟩,by rw [d]; nlinarith⟩
      · simp only [Z,circle,Complex.ofReal_add,Complex.ofReal_mul,ez]
      · simpa only [ez] using p.edge z.re (by rwa [ez])
    · right
      constructor
      · rw [Complex.norm_exp,exp_add]
        have h := exp_le_exp.mpr (p.cap z d b)
        have g : 1 ≤ exp (L*(1+X)) := one_le_exp_iff.mpr (by positivity)
        nlinarith [add_one_le_exp 1]
      · rw [d]
        nlinarith [Complex.im_le_norm z]
  · rw [Complex.norm_exp]
    linarith [add_one_le_exp (p.f p.point).re,p.grow]
  · rw [bre]
    nlinarith [p.near,Complex.im_le_norm p.point,norm_nonneg p.point,sq_nonneg p.point.im]
end Collision
