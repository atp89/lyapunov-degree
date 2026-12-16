module

public import Rays
public import Propagation

@[expose] public section

open Real
noncomputable section
namespace Collision
/-- A normalized periodic quotient cannot lose too much amplitude. -/
theorem envelope (q : ℝ → ℝ) (P A : ℝ) (posP : 0 < P) (ha : 0 ≤ A)
    (period : Function.Periodic q P) (diff : Differentiable ℝ q)
    (slope : ∀ t, deriv q t ≤ A*q t) (peak : ∃ t, q t = 1) (t : ℝ) :
    exp (-(A*P)) ≤ q t := by
  obtain ⟨x,one⟩ := peak
  obtain ⟨n,⟨u,v⟩,_⟩ := existsUnique_add_zsmul_mem_Ico posP x t
  let y := x + n • P
  have eq : q y = 1 := (period.zsmul n x).trans one
  let w := fun z => exp (-A*(z-t))*q z
  have der (z : ℝ) : HasDerivAt w (exp (-A*(z-t))*(deriv q z-A*q z)) z := by
    have h := ((((hasDerivAt_id' z).sub_const t).const_mul (-A)).exp).mul (diff z).hasDerivAt
    convert h using 1
    simp
    ring
  have mono : Antitone w := antitone_of_deriv_nonpos (fun z => (der z).differentiableAt) (by
    intro z
    rw [(der z).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (slope z)))
  have ht : w y ≤ w t := mono u
  unfold w at ht
  rw [eq,mul_one,sub_self,mul_zero,exp_zero,one_mul] at ht
  apply le_trans _ ht
  rw [exp_le_exp]
  change y < t+P at v
  nlinarith
/-- The gap at the growth point, analytic continuation and small-arc
control must be supplied. The remaining estimate is unconditional. -/
theorem transfer (q : ℝ → ℝ) (P A : ℝ) (posP : 0 < P) (ha : 0 < A)
    (period : Function.Periodic q P) (diff : Differentiable ℝ q)
    (slope : ∀ t, deriv q t ≤ A*q t) (peak : ∃ t, q t = 1)
    {U : Set ℂ} (bound : Bornology.IsBounded U)
    (F H : ℂ → ℂ) (hf : DiffContOnCl ℂ F U) (hh : DiffContOnCl ℂ H U)
    (b c p : ℝ) (hb : 0 ≤ b) (hC : 0 ≤ c) (pp : 0 < p)
    (sides : ∀ z ∈ frontier U,
      ((∃ t, ‖F z‖ ≤ 1 - q t) ∧ (H z).re ≤ 1) ∨ (‖F z‖ ≤ exp b ∧ (H z).re ≤ 0))
    (z : ℂ) (hz : z ∈ closure U) (hi : exp (-c) ≤ ‖F z‖) (hp : p ≤ (H z).re) :
    exp (-((b+c)/p)) ≤ A*P := by
  refine error_floor bound F H hf hh _ _ _ _ (mul_pos ha posP) hb hC pp ?_ z hz hi hp
  intro x hx
  rcases sides x hx with ⟨⟨t,le⟩,s⟩|r
  · left
    exact ⟨by linarith [envelope q P A posP ha.le period diff slope peak t,add_one_le_exp (-(A*P))],s⟩
  · exact Or.inr r
end Collision
