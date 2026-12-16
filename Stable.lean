module

public import Chord

@[expose] public section

open Real Finset
noncomputable section
namespace Balanced

def baseWeight (p J : ℕ) (A r x : ℝ) :=
  raw p A (r+|x|) * ((r+|x|)^2/chord r x)^J

def shiftWeight (p J : ℕ) (A r x h : ℝ) : ℂ :=
  (baseWeight p J A r x:ℂ) * ((displaced r x h / (chord r x:ℂ))^J)⁻¹

theorem uniform_width (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r x h : ℝ, 0 < r → |x| ≤ π →
      |h| ≤ 1 → |h| ≤ ε*(r+|x|) →
      displaced r x h ≠ 0 ∧ ‖((displaced r x h / (chord r x:ℂ))^J)⁻¹ - 1‖ ≤ 1/2 := by
  let f := fun z : ℂ => (z^J)⁻¹
  have co : ContinuousAt f 1 := by unfold f;fun_prop (disch:=simp)
  obtain ⟨δ,pδ,near⟩ := Metric.continuousAt_iff.mp co (1/2) (by norm_num)
  have pl : 0 < L := by unfold L; positivity
  let ε := min 1 (min 1 δ / (12*L))
  have pe : 0 < ε := by unfold ε;positivity
  have se : ε ≤ 1 := min_le_left _ _
  have bound : 6*ε*L < min 1 δ := by
    have le : ε ≤ min 1 δ / (12*L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at le
    linarith [show 0 < min 1 δ by positivity]
  refine ⟨ε,pe,se,?_⟩
  intro r x h pr hx hs hh
  obtain ⟨pc,_,cap⟩ := chord_bounds pr hx
  let z := displaced r x h / (chord r x:ℂ)
  have nz : (chord r x:ℂ) ≠ 0 := by exact_mod_cast pc.ne'
  have small : dist z 1 < min 1 δ := by
    unfold z
    rw [dist_eq_norm,div_sub_one nz,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pc,
      div_lt_iff₀ pc]
    have a := chord_change pr hs se hh
    linarith only [a,mul_lt_mul_of_pos_right bound pc,
      mul_le_mul_of_nonneg_left cap (show 0 ≤ 6*ε by positivity)]
  have g := near (small.trans_le (min_le_right _ _))
  refine ⟨?_,?_⟩
  · intro eq
    have ze : z = 0 := by simp [z,eq]
    have o := small.trans_le (min_le_left _ _)
    simp [ze] at o
  · rw [dist_eq_norm,show f 1 = 1 by simp [f]] at g
    exact g.le

theorem stable_weights (p J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (ι : Type) [Fintype ι] (A r x : ι → ℝ) (h : ℝ),
      (∀ k, 0 < A k) → (∀ k, 0 < r k) → (∀ k, |x k| ≤ π) →
      |h| ≤ 1 → (∀ k, |h| ≤ ε*(r k+|x k|)) → ∀ i,
      let w := fun k => shiftWeight p J (A k) (r k) (x k) h
      (∀ k, displaced (r k) (x k) h ≠ 0) ∧ (∑ k, w k) ≠ 0 ∧
        ‖w i / ∑ k, w k‖ ≤ 3*L^J * splitWeight p A (fun k => r k+|x k|) i := by
  obtain ⟨ε,pe,se,width⟩ := uniform_width J
  refine ⟨ε,pe,se,?_⟩
  intro ι inst A r x h pa pr hx hs small i
  let d := fun k => r k + |x k|
  have pd (k) : 0 < d k := add_pos_of_pos_of_nonneg (pr k) (abs_nonneg _)
  have rp (k) : 0 < raw p (A k) (d k) := by
    have := pd k
    have := pa k
    unfold raw
    positivity
  let u := fun k => baseWeight p J (A k) (r k) (x k)
  have lo (k) : raw p (A k) (d k) ≤ u k := by
    obtain ⟨pc,le,_⟩ := chord_bounds (pr k) (hx k)
    exact le_mul_of_one_le_right (rp k).le (one_le_pow₀ ((one_le_div pc).mpr le))
  have hi (k) : u k ≤ L^J * raw p (A k) (d k) := by
    obtain ⟨pc,_,le⟩ := chord_bounds (pr k) (hx k)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ pc).mpr le) J) (rp k).le
  have ok (k) := width _ _ _ (pr k) (hx k) hs (small k)
  refine ⟨fun k => (ok k).1,complex_split p pa pd (by unfold L;positivity) lo hi ?_ i⟩
  intro k
  change (‖(u k:ℂ) * ((displaced (r k) (x k) h / (chord (r k) (x k):ℂ))^J)⁻¹ - (u k:ℂ)‖) ≤ _
  have pu := (rp k).trans_le (lo k)
  rw [←mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pu]
  linarith only [mul_le_mul_of_nonneg_left (ok k).2 pu.le]
end Balanced
