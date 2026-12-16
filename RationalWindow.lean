module

public import Gradient

@[expose] public section

set_option maxHeartbeats 600000
open Real Collision Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace OneWindow
variable {m : ℕ} (a r : Fin m → ℝ)
def den (i : Fin m) (z : ℂ) : ℂ := 1+(r i:ℂ)-circle (-(a i))*z
def twin (i : Fin m) (z : ℂ) : ℂ := (1+(r i:ℂ))*z-conj (circle (-(a i)))
def numerator (z : ℂ) : ℂ :=
  ∑ i, (r i:ℂ)*∏ j ∈ univ.erase i, den a r j z*twin a r j z
def rational (c : ℝ) (z : ℂ) : ℂ := c*numerator a r z / (∏ i, den a r i z)^4

theorem denom_pos (pr : ∀ i, 0 < r i) (i) (z : ℂ) (le : ‖z‖ ≤ 1) :
    0 < ‖den a r i z‖ := by
  have p := pr i
  have b := norm_sub_norm_le ((1+r i:ℝ):ℂ) (circle (-(a i))*z)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,
    circle_unit,one_mul,Complex.ofReal_add,Complex.ofReal_one] at b
  unfold den
  linarith

theorem analytic (pr : ∀ i, 0 < r i) (c : ℝ) :
    AnalyticTrace (fun t => rational a r c (diskArg t)) := by
  have reg : DifferentiableOn ℂ (rational a r c) (closedBall 0 1) := by
    intro z hz
    have ne : (∏ i, den a r i z)^4 ≠ 0 :=
      pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ =>
        norm_pos_iff.mp (denom_pos a r pr i z (by simpa using hz))))
    have d1 : Differentiable ℂ (fun t => (c:ℂ)*numerator a r t) := by
      unfold numerator den twin
      fun_prop
    have d2 : Differentiable ℂ (fun t => (∏ i, den a r i t)^4) := by
      unfold den
      fun_prop
    exact (((d1 z).div (d2 z) ne).differentiableWithinAt)
  exact ⟨_,reg.diffContOnCl_ball (Set.Subset.refl _),fun _ => rfl⟩

theorem boundary (z : ℂ) (unit : ‖z‖ = 1) (i) :
    den a r i z*twin a r i z = z*(‖den a r i z‖^2:ℝ) := by
  have v : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit];norm_num
  have y : twin a r i z = z*conj (den a r i z) := by
    simp only [twin,den,map_sub,map_add,map_mul,map_one,Complex.conj_ofReal]
    linear_combination conj (circle (-(a i)))*v
  rw [y,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

def rad (z : ℂ) (i : Fin m) := ‖den a r i z‖^2
theorem numerator_eq (pr : ∀ i, 0 < r i) (z : ℂ) (unit : ‖z‖ = 1) :
    numerator a r z = z^(m-1)*((∏ j, rad a r z j)*(∑ i, r i/rad a r z i):ℝ) := by
  unfold numerator
  simp_rw [boundary a r z unit]
  rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    ←Complex.ofReal_prod,←mul_prod_erase _ (rad a r z) (mem_univ i)]
  have pos : rad a r z i ≠ 0 := (sq_pos_of_pos (denom_pos a r pr i z unit.le)).ne'
  change (r i:ℂ)*(z^(m-1)*((∏ j ∈ univ.erase i, rad a r z j:ℝ):ℂ)) = _
  rw [←Complex.ofReal_mul]
  have e : rad a r z i*(∏ j ∈ univ.erase i, rad a r z j)*(r i/rad a r z i)
      = (∏ j ∈ univ.erase i, rad a r z j)*r i := by field_simp
  rw [e,Complex.ofReal_mul]
  ring

theorem magnitude (pr : ∀ i, 0 < r i) {c : ℝ} (pc : 0 ≤ c) (z : ℂ) (unit : ‖z‖ = 1) :
    ‖rational a r c z‖ = c*(∑ i, r i/rad a r z i)/(∏ j, rad a r z j) := by
  have pos (i) : 0 < rad a r z i := sq_pos_of_pos (denom_pos a r pr i z unit.le)
  have pd : 0 < ∏ j, rad a r z j := prod_pos (fun i _ => pos i)
  have nn : 0 ≤ ∑ i, r i/rad a r z i := sum_nonneg (fun i _ => div_nonneg (pr i).le (pos i).le)
  rw [rational,numerator_eq a r pr z unit,norm_div,norm_mul,norm_mul,norm_pow,unit,
    one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pc,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg pd.le nn),norm_pow,norm_prod]
  rw [show (∏ i, ‖den a r i z‖)^4 = (∏ i, rad a r z i)^2 by
    unfold rad;rw [prod_pow,←pow_mul]]
  field_simp
end OneWindow
