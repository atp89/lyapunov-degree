module

public import DiskReal
public import Modes

@[expose] public section

open Real Metric
open scoped ComplexConjugate
noncomputable section
namespace Collision
def diskArg (t : ℝ) := circle t ^ 2
theorem arg_unit (t) : ‖diskArg t‖ = 1 := by simp [diskArg,norm_pow,circle_unit]
theorem arg_onto {z : ℂ} (h : ‖z‖ = 1) : ∃ t, diskArg t = z := by
  refine ⟨z.arg/2,?_⟩
  unfold diskArg
  rw [sq]
  have e : circle (z.arg/2) * circle (z.arg/2) = circle z.arg := by
    unfold circle
    rw [←Complex.exp_add]
    push_cast
    congr 1
    ring
  exact e.trans (on_circle h)

def AnalyticTrace (u : ℝ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) ∧ ∀ t, f (diskArg t) = u t

private theorem remove_pair (a z : ℂ) (hz : ‖z‖ = 1) :
    z * ((2 * (conj a * z).re : ℝ) : ℂ) = a + conj a * z^2 := by
  rw [←Complex.add_conj,map_mul,starRingEnd_self_apply]
  have m : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  linear_combination a*m

/-- Shift the analytic boundary spectrum back by n. Reality forces
the opposite cutoff. The construction removes one pair per step. -/
theorem synthesis (n : ℕ) (u : ℝ → ℝ)
    (h : AnalyticTrace (fun t => diskArg t ^ n * u t)) : Slice (2*n) u := by
  induction n generalizing u with
  | zero =>
    obtain ⟨f,hf,eq⟩ := h
    simp only [pow_zero,one_mul] at eq
    have r (z) (hz : ‖z‖ = 1) : (f z).im = 0 := by
      obtain ⟨t,rfl⟩ := arg_onto hz
      rw [eq,Complex.ofReal_im]
    have eu : u = fun _ => (f 0).re := by
      funext t
      have c := real_boundary hf r _ (arg_unit t)
      rw [eq] at c
      exact congrArg Complex.re c
    rw [eu,mul_zero]
    exact form_slice (Cubic.Form.const _)
  | succ n ih =>
    obtain ⟨f,hf,eq⟩ := h
    let a := f 0
    let b := fun t => 2 * (conj a * diskArg t ^ (n+1)).re
    have hb : Slice (2*(n+1)) b := by
      have m := (harmonic (conj a) (2*(n+1))).1
      unfold b diskArg
      simp only [pow_mul] at m
      simpa only [two_mul] using slice_add m m
    let g := fun z : ℂ => dslope f 0 z - conj a * z^(2*n+1)
    have hg : DiffContOnCl ℂ g (ball 0 1) :=
      (drop_constant hf).sub (Differentiable.diffContOnCl (f:=fun z : ℂ => conj a * z^(2*n+1)) (by fun_prop))
    have step : Slice (2*n) (fun t => u t - b t) := by
      apply ih
      refine ⟨g,hg,?_⟩
      intro t
      have nz : diskArg t ≠ 0 := norm_ne_zero_iff.mp (by rw [arg_unit]; norm_num)
      apply mul_left_cancel₀ nz
      have d := sub_smul_dslope f 0 (diskArg t)
      rw [sub_zero,smul_eq_mul,eq] at d
      have pair := remove_pair a (diskArg t^(n+1)) (by rw [norm_pow,arg_unit,one_pow])
      change diskArg t ^ (n+1) * (b t:ℂ) = _ at pair
      unfold g
      rw [mul_sub,d]
      simp only [Complex.ofReal_sub, pow_succ, pow_mul] at pair ⊢
      unfold a at *
      linear_combination pair
    have v := slice_add (show Slice (2*(n+1)) (fun t => u t-b t) by
      rw [Nat.mul_succ];exact pad step) hb
    simpa only [sub_add_cancel] using v
end Collision
