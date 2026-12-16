module

public import Synthesis
public import Correct

@[expose] public section

open Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace Collision
variable {ι : Type} [Fintype ι]
theorem AnalyticTrace.mul {u v} (a : AnalyticTrace u) (b : AnalyticTrace v) :
    AnalyticTrace (fun t => u t * v t) := by
  obtain ⟨f,hf,ef⟩ := a
  obtain ⟨g,hg,eg⟩ := b
  exact ⟨fun z => f z * g z,⟨hf.1.mul hg.1,hf.2.mul hg.2⟩,fun t => by simp only [ef,eg]⟩

theorem trace_sum {u : ι → ℝ → ℂ} (h : ∀ i, AnalyticTrace (u i)) :
    AnalyticTrace (fun t => ∑ i, u i t) := by
  classical
  suffices ∀ s : Finset ι, AnalyticTrace (fun t => ∑ i ∈ s, u i t) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,differentiable_const _ |>.diffContOnCl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,ef⟩ := h i
    obtain ⟨g,hg,eg⟩ := ih
    exact ⟨fun z => f z + g z,⟨hf.1.add hg.1,hf.2.add hg.2⟩,fun t => by simp only [ef,eg,sum_insert hi]⟩

def part (v e : ℂ) : ℝ := 2 * (conj v * e).re
theorem part_identity (v e : ℂ) (h : ‖v‖ = 1) :
    v * (part v e : ℂ) = e + v^2*conj e := by
  unfold part
  rw [←Complex.add_conj,map_mul,starRingEnd_self_apply]
  have m : v * conj v = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num
  linear_combination e*m

def correction (v : ℝ → ℂ) (e : ι → ℝ → ℂ) (t : ℝ) : ℝ :=
  1 + ∑ i, part (v t) (e i t)

theorem cancellation {n : ℕ} {a : ℝ → ℝ} {v R : ℝ → ℂ} {χ e : ι → ℝ → ℂ}
    (unit : ∀ t, ‖v t‖ = 1) (factor : ∀ t, R t * v t = diskArg t ^ n * a t)
    (an : AnalyticTrace R) (pu : ∀ t, ∑ i, χ i t = 1)
    (res : ∀ i, AnalyticTrace (fun t =>
      χ i t * (v t + v t^2 * conj (∑ j, e j t)) + e i t)) :
    Slice (2*n) (fun t => a t * correction v e t) := by
  apply synthesis
  have y := an.mul (trace_sum res)
  convert y using 1
  funext t
  rw [Complex.ofReal_mul,←mul_assoc,←factor,mul_assoc]
  congr 1
  unfold correction
  rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum,mul_add,mul_one,mul_sum,
    sum_add_distrib,←sum_mul,pu,one_mul]
  simp_rw [part_identity _ _ (unit t)]
  rw [sum_add_distrib,←mul_sum,map_sum]
  ring
end Collision
