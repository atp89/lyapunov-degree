module

public import EscapeDisk
public import Grid

@[expose] public section

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace Ordered
variable {m : ℕ}
theorem base_product (b s : Fin m → ℝ)
    (bn : ∀ j, 0 ≤ b j) (bo : ∀ j, b j ≤ 1) (sn : ∀ j, 0 ≤ s j)
    (sp : ∀ j, s j ≤ Real.pi) :
    volume (fun j => b j+s j) ≤ J^m * ∏ j, base (b j) (s j) := by
  have v := prod_le_prod₀ (s:=univ) (f:=fun j => (b j+s j)^2) (fun _ _ => sq_nonneg _)
    (fun j _ => (base_bounds (bn j) (bo j) (sn j) (sp j)).1)
  simpa only [volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using v
/-- Each row gives the distances at a probe. No separation of the sites is needed. -/
structure Samples (m : ℕ) where
  i : Fin m
  b : Fin m → ℝ
  u : Fin m → ℝ
  s : Fin (m+1) → Fin m → ℝ
  x : Fin (m+1) → ℝ
  R : ℝ
  L : ℝ
  v : ℝ
  c : ℝ
  pL : 1 ≤ L
  pc : 1 ≤ c
  pu : ∀ j, 0 < u j
  bn : ∀ j, 0 ≤ b j
  bo : ∀ j, b j ≤ 1
  sn : ∀ k j, 0 ≤ s k j
  sp : ∀ k j, s k j ≤ Real.pi
  side : ∀ k, |x k| ≤ 1/4
  short : u i ≤ 2*R
  long : ∀ k, L*R ≤ b i+s k i
  tri : ∀ k j, u j ≤ (b j+s k j)+3*(L*R)
  size : 3*(L*R) ≤ (c-1)*v
  sep : ∀ k l, k ≠ l → ∀ j, 2*v ≤ (b j+s k j)+(b j+s l j)
namespace Samples
variable (p : Samples m)
def raw (k : Fin (m+1)) := ∏ j, base (p.b j) (p.s k j)
theorem boost {T : ℝ} (big : T*((p.c^2)^m*J^m) < (p.L/2)^2) :
    ∃ k, T*volume p.u < p.raw k := by
  obtain ⟨k,h⟩ := probe p.i p.u (fun k j => p.b j+p.s k j)
    p.pL p.pc (fun j => (p.pu j).le) (fun k j => add_nonneg (p.bn j) (p.sn k j))
    p.short p.long p.tri p.size p.sep
  have c := p.pc
  have pos : 0 < volume p.u := prod_pos fun j _ => pow_pos (p.pu j) _
  have pj := jp
  have u := base_product p.b (p.s k) p.bn p.bo (p.sn k) (p.sp k)
  refine ⟨k,lt_of_mul_lt_mul_left ?_ (show 0 ≤ (p.c^2)^m * J^m by positivity)⟩
  unfold raw
  linarith only [mul_lt_mul_of_pos_right big pos,h,
    mul_le_mul_of_nonneg_left u (show 0 ≤ (p.c^2)^m by positivity)]
theorem escape_from_samples (G : ℂ → ℂ) {A B : ℝ} (pa : 0 < A)
    (analytic : DiffContOnCl ℂ G (ball 0 1))
    (sym : ∀ z, ‖z‖ = 1 → (G (conj z)).re = -(G z).re)
    (origin : -(deriv G 0).im ≤ B)
    (values : ∀ k, A*p.raw k ≤ -(deriv G (p.x k:ℂ)).im * volume p.u)
    (big : ((4*B+8)/A)*((p.c^2)^m*J^m) < (p.L/2)^2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < z.im ∧ (G z).re < -1 := by
  obtain ⟨k,h⟩ := p.boost big
  have pos : 0 < volume p.u := prod_pos fun j _ => pow_pos (p.pu j) _
  rw [div_mul_eq_mul_div,div_lt_iff₀ pa] at h
  have up : 4*B+8 < -(deriv G (p.x k:ℂ)).im := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [h,values k]
  exact Moment.escape analytic sym (p.side k) zero_lt_one (by linarith)
end Samples
end Ordered
