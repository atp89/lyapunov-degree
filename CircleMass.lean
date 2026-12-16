module

public import Density
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory Real Finset
noncomputable section
namespace Balanced
def arc := volume.restrict (Set.Ioc (0:ℝ) (2*π))

theorem radial {r : ℝ} (pr : 0 < r) :
    (∫ x in -π..π, r/(r+|x|)^2) ≤ 2 := by
  let f := fun x : ℝ => r/(r+|x|)^2
  have co : Continuous f := by
    unfold f
    exact Continuous.div (f:=fun _ : ℝ => r) (g:=fun x : ℝ => (r+|x|)^2) continuous_const (by fun_prop) (fun x => by positivity)
  have pos : (∫ x in (0:ℝ)..π, f x) ≤ 1 := by
    have e : (∫ x in (0:ℝ)..π, f x) = π/(r+π)-0/(r+0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => x/(r+x)) _
        (co.intervalIntegrable _ _)
      intro x hx
      rw [Set.uIcc_of_le pi_pos.le] at hx
      have px := hx.1
      have a : 0 < r+x := by linarith
      have g := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add r) a.ne'
      convert g using 1
      · unfold f
        rw [abs_of_nonneg px]
        ring
    rw [e,zero_div,sub_zero,div_le_one (by positivity)]
    linarith
  have neg : (∫ x in -π..(0:ℝ), f x) = ∫ x in (0:ℝ)..π, f x := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a := -π) (b:=0) f)
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable (-π) 0) (co.intervalIntegrable 0 π)]
  linarith

structure Circular (r : ℝ) (d : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : Continuous d
  le : ∀ t, r ≤ d t
  periodic : Function.Periodic d (2*π)
  chart : ∃ a : ℝ, ∀ x ∈ Set.Icc (-π) π, d (x+a) = r+|x|

theorem circle_mass {r : ℝ} {d : ℝ → ℝ} (h : Circular r d) :
    Integrable (fun x => r/d x^2) arc ∧ (∫ x, r/d x^2 ∂arc) ≤ 2 := by
  let f := fun x => r/d x^2
  have p := h.pos
  have co : Continuous f := Continuous.div (f:=fun _ : ℝ => r) (g:=fun x => (d x)^2) continuous_const (h.cont.pow 2)
    (fun x => pow_ne_zero 2 (p.trans_le (h.le x)).ne')
  have per : Function.Periodic f (2*π) := fun x => by simp only [f,h.periodic x]
  obtain ⟨a,ha⟩ := h.chart
  have ge : 0 ≤ 2*π := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ge).mp (co.intervalIntegrable _ _),?_⟩
  change (∫ x in Set.Ioc (0:ℝ) (2*π), f x) ≤ 2
  rw [←intervalIntegral.integral_of_le ge]
  have e := per.intervalIntegral_add_eq 0 (-π+a)
  rw [zero_add,show -π+a+2*π = π+a by ring] at e
  rw [e,←intervalIntegral.integral_comp_add_right f a]
  apply le_trans _ (radial p)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
  intro t ht
  simp only [f,ha t ht]

theorem total_mass {ι : Type} [Fintype ι] {r : ι → ℝ} {d : ℝ → ι → ℝ}
    (h : ∀ i, Circular (r i) (fun t => d t i)) :
    Integrable (fun t => density r (d t)) arc ∧
    (∫ t, density r (d t) ∂arc) ≤ Fintype.card ι * (2:ℝ) := by
  let f := fun i t => r i / d t i ^2
  have hi (i) (_ : i ∈ (univ : Finset ι)) : Integrable (f i) arc := (circle_mass (h i)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold density
  rw [integral_finsetSum _ hi]
  apply (sum_le_sum (s:=univ) (fun i _ => (circle_mass (h i)).2)).trans
  simp
end Balanced
