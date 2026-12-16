module

public import Generator

@[expose] public section

open Real Collision Metric
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w d : ℝ} {P : Profile m p M} {Y : ℂ → ℂ}
namespace Generator
variable (F : Generator P w Y)
include F
theorem weight (d : ℝ) : Weight (angular Y d) d 2 (qfun Y) (disk Y) := by
  refine ⟨fun _ => exp_pos _,?_,?_,?_,?_⟩
  · intro t
    unfold qfun
    rw [circle_mode,circle_mode]
    have id : circle (t+2*π) = circle t := by
      unfold circle;push_cast;rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
    rw [id]
  · intro t
    have v := (F.derive ((2*t:ℝ):ℂ) (by simpa using F.pw.le)).real_of_complex
    have h : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
    have a := (v.comp t h).neg.exp
    unfold qfun angular
    rw [Complex.mul_I_re] at a
    have b : HasDerivAt (qfun Y) (exp (-(Y (mode ((2*t:ℝ):ℂ))).re) *
      -(-(D Y ((2*t:ℝ):ℂ)).im * 2)) t := a
    convert b using 1 <;> first | rfl | (push_cast;ring)
  · have an : DifferentiableOn ℂ (disk Y) (closedBall 0 1) := by
      intro z hz
      have u : ‖z‖ ≤ 1 := by simpa using hz
      have r : z^2 ∈ closedBall (0:ℂ) (exp w) := by
        rw [mem_closedBall,dist_zero_right,norm_pow]
        exact (pow_le_one₀ (norm_nonneg _) u).trans (one_le_exp_iff.mpr F.pw.le)
      exact (((F.analytic _ r).differentiableAt.comp (f:=fun x : ℂ => x^2) z
        (differentiableAt_id.pow 2)).cexp).differentiableWithinAt
    exact an.diffContOnCl_ball (Set.Subset.refl _)
  · intro t
    rw [←edge,Complex.norm_exp,show (H Y ((2*t:ℝ):ℂ)).re = 0 from F.strip.zero _,Real.exp_zero]
def basis (d : ℝ) : Basis P w d (angular Y d) :=
  ⟨F.strip,qfun Y,disk Y,F.weight d,edge Y⟩
end Generator
/-- Uniform in the analytic generator, d, site angles, multiplicities and lifts. -/
theorem angular_obstruction (m : ℕ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Generator P w Y → P.sigma ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, Cert (angular Y d) j → scale P.sigma d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := uniform_obstruction m pp pm pw
  exact ⟨B,τ,hb,pt,fun P Y F sm d hd => v P d _ (F.basis d) sm hd (F.floor d)⟩
end DegreeLaw
