module

public import Envelope
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Real Metric Finset
noncomputable section
namespace Collision
def circle (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
theorem circle_unit (t : ℝ) : ‖circle t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem on_circle {z : ℂ} (hz : ‖z‖ = 1) : circle z.arg = z := by
  apply Complex.ext
  · simpa [circle,hz,Complex.exp_ofReal_mul_I_re] using Complex.norm_mul_cos_arg z
  · simpa [circle,hz,Complex.exp_ofReal_mul_I_im] using Complex.norm_mul_sin_arg z

theorem poly_lift {D : ℕ} {u : ℝ → ℝ} (hu : Slice D u) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ t, P (circle t) = circle t ^ D * u t := by
  obtain ⟨c,h⟩ := hu.1
  let X := fun w : ℂ => (1+w^2)/2
  let Y := fun w : ℂ => (1-w^2)*Complex.I/2
  refine ⟨fun w => ∑ i ∈ range (D+1), (c i : ℂ)*X w^i*Y w^(D-i),?_,?_⟩
  · apply Differentiable.fun_sum
    intro i hi
    unfold X Y
    fun_prop
  intro t
  have eq : (cos t : ℂ)^2+(sin t : ℂ)^2=1 := by exact_mod_cast cos_sq_add_sin_sq t
  have x : X (circle t) = circle t * cos t := by
    unfold X circle
    rw [Complex.exp_ofReal_mul_I]
    linear_combination -(1/2)*eq + (sin t:ℂ)^2/2 * Complex.I_sq
  have y : Y (circle t) = circle t * sin t := by
    unfold Y circle
    rw [Complex.exp_ofReal_mul_I]
    linear_combination -Complex.I/2*eq - ((sin t:ℂ)^2*Complex.I/2+(cos t:ℂ)*sin t)*Complex.I_sq
  rw [h]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [x,y,mul_pow,mul_pow]
  have e : circle t ^ D = circle t^i*circle t^(D-i) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [e,Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem disk_bound {P : ℂ → ℂ} (hp : DiffContOnCl ℂ P (ball 0 1))
    (h : ∀ t, ‖P (circle t)‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖P z‖ ≤ 1 := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hp
  · intro w hw
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hw
    simpa only [on_circle hw] using h w.arg
  · rwa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
end Collision
