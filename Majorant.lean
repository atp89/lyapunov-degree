module

public import CircleMass

@[expose] public section

open Finset Real MeasureTheory
noncomputable section
namespace Balanced
variable {ι : Type} [Fintype ι]

theorem finite_geometric {ε D r : ℝ} (pe : 0 < ε) (se : ε ≤ 1) (pd : 0 < D)
    (sd : ε*D ≤ 1) (pr : 0 < r) (s : Finset ℕ) :
    ∑ k ∈ s, (1+r*k)*exp (-(ε*D))^k ≤ 4/ε^2*((1+r/D)/D) := by
  obtain ⟨sm,le⟩ := Collision.geometric_budget (mul_pos pe pd) sd pr.le
  apply ((sm.sum_le_tsum s (fun k _ => by positivity)).trans le).trans
  field_simp
  nlinarith

def major (p : ℕ) (C ε c D Y : ℝ) (A d : ι → ℝ) (i : ι) (k : ℕ) :=
  C * splitWeight p A d i * A i^p * exp (-(2*c*Y)) * exp (-(ε*D))^k

theorem finite_major (p : ℕ) {C ε c T Y : ℝ}
    (hC : 0 ≤ C) (pe : 0 < ε) (se : ε ≤ 1) (hc : 0 < c) (ht : 1 ≤ T)
    {A r d : ι → ℝ} (pr : ∀ i, 0 < r i) (dr : ∀ i, r i ≤ d i)
    (pa : ∀ i, 0 < A i) (i j : ι) (near : ∀ k, d j ≤ d k) (sd : ε*d j ≤ 1)
    (localBound : A j ≤ Y) (floor : T*d j ≤ A j*r j) (s : Finset ℕ) :
    ∑ k ∈ s, (1+r i*k)*major p C ε c (d j) Y A d i k ≤
      C*(4/ε^2)*constant p c T * density r d := by
  have pd (k) := (pr k).trans_le (dr k)
  let W := C * splitWeight p A d i * A i^p * exp (-(2*c*Y))
  have wp := weight_pos p pa pd i
  have ai := pa i
  have w : 0 ≤ W := by unfold W;positivity
  have g := mul_le_mul_of_nonneg_left (finite_geometric pe se (pd j) sd (pr i) s) w
  rw [mul_sum] at g
  apply le_trans _ (le_trans g _)
  · apply le_of_eq
    apply sum_congr rfl
    intro k _
    unfold major W
    ring
  · have x := mul_le_mul_of_nonneg_left (pointwise p hc ht pr dr pa i j near localBound floor)
      (show 0 ≤ C*(4/ε^2) by positivity)
    unfold W
    convert x using 1 <;> ring

theorem sum_from_integrals {u : ℕ → ℝ} (un : ∀ k, 0 ≤ u k)
    {g : ℕ → ℝ → ℝ} {M : ℝ → ℝ} (hi : ∀ k, Integrable (g k) arc)
    (hm : Integrable M arc) (bd : ∀ k, u k ≤ ∫ t, g k t ∂arc)
    (compare : ∀ t (s : Finset ℕ), ∑ k ∈ s, g k t ≤ M t) :
    Summable u ∧ ∑' k, u k ≤ ∫ t, M t ∂arc := by
  have h (s : Finset ℕ) : ∑ k ∈ s, u k ≤ ∫ t, M t ∂arc := by
    apply (sum_le_sum (s:=s) (fun k _ => bd k)).trans
    rw [←integral_finsetSum s (fun k _ => hi k)]
    exact integral_mono (integrable_finsetSum s (fun k _ => hi k)) hm (fun t => compare t s)
  have su := summable_of_sum_le un h
  exact ⟨su,su.tsum_le_of_sum_le h⟩
end Balanced
