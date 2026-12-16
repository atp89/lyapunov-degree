module

public import Fading

@[expose] public section

open Ordered Collision Real
noncomputable section
namespace Soft
variable {m : ℕ} {n K ρ l γ : ℝ}
def fade (n K ρ l γ : ℝ) := l*exp (-(γ*(max K (n*ρ)-K)))
theorem fadeRange (pl : 0 < l) (pg : 0 ≤ γ) :
    0 ≤ fade n K ρ l γ ∧ fade n K ρ l γ ≤ l := by
  unfold fade
  exact ⟨by positivity, mul_le_of_le_one_right pl.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pg (sub_nonneg.mpr (le_max_left _ _)))))⟩
theorem active (f : Ordered.Frame m) (pn : 0 < n) (eq : f.t=K/n)
    (least : ∀ i, ρ ≤ mass (f.b i) (fun j => f.a i j+f.b j)) (ex : ∃ i,f.core i) :
    fade n K ρ l γ = l := by
  obtain ⟨i,hi⟩ := ex
  have cmp : ρ ≤ K/n := by
    rw [←eq,←f.eq i]
    apply (least i).trans
    rcases hi.1.eq_or_lt with h|h
    · rw [h]
    · exact (mass_strict (fun j => add_nonneg (f.an i j) (f.bn j)) (f.bn i) h).le
  have h : n*ρ ≤ K := by rw [mul_comm];exact (le_div_iff₀ pn).mp cmp
  simp [fade,max_eq_left h]
end Soft
