module
public import Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Cubic
noncomputable section

@[expose] public def len2 (v : ℝ × ℝ) := v.1^2+v.2^2

-- Real and imaginary components of the two complex test identities.
-- The second identity has (2z+i*c)v on its left and
-- -w+(1-|v|²)u-v²*conj(w) on its right.
@[expose] public def Tests (u v w : ℝ × ℝ) (z c : ℝ) :=
  v.1*w.1+v.2*w.2 = -z ∧
  2*z*v.1-c*v.2 = -w.1+(1-len2 v)*u.1-((v.1^2-v.2^2)*w.1+2*v.1*v.2*w.2) ∧
  2*z*v.2+c*v.1 = -w.2+(1-len2 v)*u.2-(2*v.1*v.2*w.1-(v.1^2-v.2^2)*w.2)

/-- A partial table of norms and reflections. No relation at any site beyond
the first nonpositive pivot is required. At a positive pivot the next pivot
must be computed even if it is zero or negative. -/
@[expose] public def PivotTable (N : ℕ) (c : ℕ → ℝ) (z t : ℝ)
    (r : ℕ → ℝ × ℝ) (h : ℕ → ℝ) :=
  r 0 = (1,0) ∧ r 1 = (-z,t) ∧ h 0 = 1 ∧
  (∀ i ≤ N, (∀ j ≤ i, 0 < h j) →
    h (i+1) = h i * (1-len2 (r (i+1)))) ∧
  (∀ i < N, (∀ j ≤ i+1, 0 < h j) →
    Tests (r i) (r (i+1)) (r (i+2)) z (c i))

private def jump (u v : ℝ × ℝ) (c : ℝ) :=
  (u.1+c/(1-len2 v)*v.2,u.2-c/(1-len2 v)*v.1)

private theorem extract (u v w : ℝ × ℝ) (z c : ℝ)
    (h : Tests u v w z c) (small : len2 v < 1) : w = jump u v c := by
  obtain ⟨prod,re,im⟩ := h
  have pos := sub_pos.mpr small
  have hr : (1-len2 v)*w.1 = (1-len2 v)*u.1+c*v.2 := by
    unfold len2 at re ⊢
    linarith only [re, congrArg (fun q : ℝ => 2*q*v.1) prod]
  have hi : (1-len2 v)*w.2 = (1-len2 v)*u.2-c*v.1 := by
    unfold len2 at im ⊢
    linarith only [im, congrArg (fun q : ℝ => 2*q*v.2) prod]
  apply Prod.ext
  · change w.1 = u.1+c/(1-len2 v)*v.2
    field_simp; linarith only [hr]
  · change w.2 = u.2-c/(1-len2 v)*v.1
    field_simp; linarith only [hi]

/-- Seedwise equivalence for any partial pivot table. -/
public theorem pivot_positive (N : ℕ) (c : ℕ → ℝ) (z t : ℝ)
    (r : ℕ → ℝ × ℝ) (h : ℕ → ℝ) (data : PivotTable N c z t r h) :
    (∀ i ≤ N+1, 0 < h i) ↔
      ∃ s : ℕ → ℝ × ℝ, s 0 = (1,0) ∧ s 1 = (-z,t) ∧
        (∀ i ≤ N, len2 (s (i+1)) < 1) ∧
        ∀ i < N, let u := s i
                 let v := s (i+1)
                 let b := c i / (1 - len2 v)
                 s (i+2) = (u.1+b*v.2,u.2-b*v.1) := by
  obtain ⟨r0,r1,h0,law,tests⟩ := data
  constructor
  · intro good
    have small (i : ℕ) (hi : i ≤ N) : len2 (r (i+1)) < 1 := by
      have g := good (i+1) (by omega)
      rw [law i hi (fun j hj => good j (by omega))] at g
      exact sub_pos.mp (pos_of_mul_pos_right g (good i (by omega)).le)
    exact ⟨r,r0,r1,small,fun i hi =>
      extract _ _ _ _ _ (tests i hi (fun j hj => good j (by omega))) (small _ hi.le)⟩
  · rintro ⟨s,s0,s1,inside,recF⟩
    have matchers : ∀ i ≤ N+1, (∀ j ≤ i, 0 < h j) ∧ r i = s i ∧ r (i+1) = s (i+1) ∨
        (i = N+1 ∧ ∀ j ≤ i, 0 < h j) := by
      intro i
      induction i with
      | zero =>
        intro _
        left
        refine ⟨?_,r0.trans s0.symm,r1.trans s1.symm⟩
        intro j hj
        rw [show j = 0 by omega,h0]; norm_num
      | succ i ih =>
        intro hi
        have le : i ≤ N := by omega
        rcases ih (by omega) with ⟨pos,ea,eb⟩|⟨bad,_⟩
        · have next : 0 < h (i+1) := by
            rw [law i le pos,eb]
            exact mul_pos (pos i le_rfl) (sub_pos.mpr (inside i le))
          have prefixPos (j : ℕ) (hj : j ≤ i+1) : 0 < h j := by
            by_cases hj' : j ≤ i
            · exact pos j hj'
            · rw [show j = i+1 by omega]; exact next
          by_cases lt : i < N
          · left
            refine ⟨prefixPos,eb,?_⟩
            have step := extract _ _ _ _ _ (tests i lt prefixPos) (by rw [eb]; exact inside i le)
            rw [ea,eb] at step
            exact step.trans (show s (i+2) = jump (s i) (s (i+1)) (c i) from recF i lt).symm
          · exact Or.inr ⟨by omega,prefixPos⟩
        · omega
    exact (matchers _ le_rfl).elim (fun h => h.1) (fun h => h.2)

/-- One candidate table for every real seed suffices. -/
public theorem pivot_iff (N : ℕ) (c : ℕ → ℝ) (z : ℝ)
    (r : ℝ → ℕ → ℝ × ℝ) (h : ℝ → ℕ → ℝ)
    (valid : ∀ t, PivotTable N c z t (r t) (h t)) :
    Orbit N c z ↔ ∃ t, ∀ i ≤ N+1, 0 < h t i := by
  constructor
  · rintro ⟨s,s0,s1,sm,recF⟩
    refine ⟨(s 1).2,(pivot_positive _ _ _ _ _ _ (valid _)).mpr ?_⟩
    exact ⟨s,s0,Prod.ext s1 rfl,sm,recF⟩
  · rintro ⟨t,good⟩
    obtain ⟨s,s0,s1,sm,recF⟩ := (pivot_positive _ _ _ _ _ _ (valid t)).mp good
    exact ⟨s,s0,by rw [s1],sm,recF⟩
end
end Cubic

