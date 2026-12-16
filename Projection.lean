module

public import Majorant

@[expose] public section

open Finset Real MeasureTheory
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]

structure Geometry (ι : Type) [Fintype ι] where
  n : ℝ
  r : ι → ℝ
  d : ℝ → ι → ℝ
  b : ι → ℝ
  a : ι → ι → ℝ
  j : ℝ → ι
  pn : 0 < n
  circ : ∀ i, Circular (r i) (fun t => d t i)
  bn : ∀ i, 0 ≤ b i
  br : ∀ i, b i ≤ r i
  nn : ∀ i k, 0 ≤ a i k
  tri : ∀ t i k, a i k ≤ (d t i-r i)+(d t k-r k)
  near : ∀ t k, d t (j t) ≤ d t k

namespace Geometry
variable (g : Geometry ι)
def F (i : ι) := ∏ k, (g.r i+g.a i k+g.b k)^2
def mass (i : ι) := g.n*g.r i*g.F i
def A (t : ℝ) (i : ι) := g.n*g.d t i*g.F i
def D (t : ℝ) := g.d t (g.j t)
def Y (t : ℝ) := g.n*g.D t*(4^Fintype.card ι * ∏ k, (g.d t k)^2)
theorem fp (i : ι) : 0 < g.F i := by
  apply prod_pos
  intro k _
  exact sq_pos_of_pos (by linarith [(g.circ i).pos,g.nn i k,g.bn k])
theorem mass_pos (i : ι) : 0 < g.mass i :=
  mul_pos (mul_pos g.pn (g.circ i).pos) (g.fp i)
theorem ap (t : ℝ) (i : ι) : 0 < g.A t i :=
  mul_pos (mul_pos g.pn ((g.circ i).pos.trans_le ((g.circ i).le t))) (g.fp i)
theorem closest (t : ℝ) : g.A t (g.j t) ≤ g.Y t := by
  apply mul_le_mul_of_nonneg_left _ (mul_pos g.pn
    ((g.circ (g.j t)).pos.trans_le ((g.circ (g.j t)).le t))).le
  exact nearest_product (fun k => (g.circ k).pos) g.br g.bn (g.nn _) (g.tri t _) (g.near t)

def prefactor (p : ℕ) (C ε c T : ℝ) :=
  C*(4/ε^2)*constant p c T

/-- Integrated projection bound following a contour representation.
V includes the path derivative and Fourier normalization. The k=0
coefficient can be retained. No separation or height ratio is used. -/
theorem projection (p : ℕ) (i : ι) {C ε c T : ℝ}
    (hC : 0 ≤ C) (pe : 0 < ε) (se : ε ≤ 1) (hc : 0 < c) (ht : 1 ≤ T)
    (floor : ∀ k, T ≤ g.mass k) (short : ∀ t, ε*g.D t ≤ 1)
    (V z : ℝ → ℂ) (coeff : ℕ → ℂ)
    (hi : ∀ k : ℕ, Integrable (fun t => V t * z t^k) arc)
    (contour : ∀ k, coeff k = ∫ t, V t * z t^k ∂arc)
    (decay : ∀ t, ‖z t‖ ≤ exp (-(ε*g.D t)))
    (amplitude : ∀ t, g.mass i ^ p * ‖V t‖ ≤
      C * splitWeight p (g.A t) (g.d t) i * g.A t i^p * exp (-(2*c*g.Y t))) :
    Summable (fun k : ℕ => (1+g.r i*k)*‖coeff k‖) ∧
    ∑' k : ℕ, (1+g.r i*k)*‖coeff k‖ ≤
      prefactor p C ε c T * (Fintype.card ι * 2) / g.mass i ^ p := by
  let L := prefactor p C ε c T
  have lp : 0 ≤ L := by unfold L prefactor constant; positivity
  have mp := pow_pos (g.mass_pos i) p
  let B := fun k : ℕ => 1+g.r i*k
  have bp (k) : 0 < B k := by have := (g.circ i).pos; unfold B; positivity
  let u := fun k => B k*‖coeff k‖
  let f := fun (k : ℕ) (t : ℝ) => B k*‖V t*z t^k‖
  have fi (k) : Integrable (f k) arc := (hi k).norm.const_mul _
  have bd (k) : u k ≤ ∫ t, f k t ∂arc := by
    unfold u f
    rw [contour,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (bp k).le
  obtain ⟨intM,leM⟩ := total_mass g.circ
  have compare (t) (s : Finset ℕ) : ∑ k ∈ s, f k t ≤ L/g.mass i^p*density g.r (g.d t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ mp,sum_mul]
    have fl : T*g.D t ≤ g.A t (g.j t)*g.r (g.j t) := by
      have m := mul_le_mul_of_nonneg_right (floor (g.j t))
        ((g.circ (g.j t)).pos.trans_le ((g.circ (g.j t)).le t)).le
      unfold A D
      unfold mass at m
      linarith only [m]
    apply le_trans _ (finite_major p hC pe se hc ht (fun k => (g.circ k).pos)
      (fun k => (g.circ k).le t) (g.ap t) i (g.j t) (g.near t) (short t) (g.closest t) fl s)
    apply sum_le_sum
    intro k _
    unfold f major
    rw [norm_mul]
    have h := mul_le_mul (amplitude t)
      (pow_le_pow_left₀ (norm_nonneg _) (decay t) k) (by positivity)
      ((mul_nonneg mp.le (norm_nonneg _)).trans (amplitude t))
    have q := mul_le_mul_of_nonneg_left h (bp k).le
    rw [norm_pow]
    unfold B D at q
    unfold B
    linarith only [q]
  obtain ⟨su,sb⟩ := sum_from_integrals (fun k => mul_nonneg (bp k).le (norm_nonneg _))
    fi (intM.const_mul (L/g.mass i^p)) bd compare
  refine ⟨su,sb.trans ?_⟩
  rw [integral_const_mul,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left leM lp) mp.le
end Geometry
end Balanced
