module
public import StringLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

private structure Row where
  p : F
  s : F
  r : ℂ
  h : ℝ
private def nextR (M : Mean) (a : Row) := -ip M (Z 1*a.p) a.s / a.h
private def next (M : Mean) (a : Row) : Row :=
  let w := nextR M a
  ⟨Z 1*a.p + K w*a.s, a.s+K (conj w)*(Z 1*a.p),w,a.h*(1-normSq w)⟩
private def row (M : Mean) : ℕ → Row
  | 0 => ⟨1,1,1,1⟩
  | i+1 => next M (row M i)

variable {n j : ℕ} {C z : ℝ} {M : Mean}
private def ok (M : Mean) (j : ℕ) :=
  OP M j (row M j).p (row M j).s (row M j).r (row M j).h
private theorem chooseR (pos : 0 < (row M j).h) :
    ip M (Z 1*(row M j).p) (row M j).s = -(row M (j+1)).r * (row M j).h := by
  change _ = -(nextR M (row M j))*_
  unfold nextR; rw [←neg_div,neg_neg,div_mul_cancel₀ _ (by exact_mod_cast pos.ne')]

private theorem valid (g : RealM M) (one : M 1 = 1) (j : ℕ)
    (pos : ∀ i < j, 0 < (row M i).h) : ok M j := by
  induction j with
  | zero => exact firstOP one
  | succ j ih =>
    exact advance (ih (fun i l => pos i (by omega))) g (chooseR (pos j (by omega)))

private theorem table (g : RealM M) (one : M 1 = 1) (mom : Moments n C z M) :
    PivotTable n (linearRate C n) z (-(M (Z 1)).im)
      (fun i => pair (row M i).r) (fun i => (row M i).h) := by
  refine ⟨rfl,?_,rfl,?_,?_⟩
  · have eq := mom 0 (by omega) (by omega)
    rw [z0,mul_one,map_add,←zstar,g,one] at eq
    have re := congrArg Complex.re eq
    simp at re
    change pair (-(ip M (Z 1*1) 1)/(1:ℂ)) = _
    simp [pair,ip]
    linarith
  · intro j _ _
    rw [plen]; rfl
  · intro j l pos
    have old := valid g one j (fun i a => pos i (by omega))
    have current := valid g one (j+1) (fun i a => pos i (by omega))
    exact stringLaw mom g l old current (pos _ le_rfl) rfl rfl (chooseR (pos _ le_rfl))

private theorem pdZero (one : M 1 = 1) : PD 0 M := by
  intro p h ne
  obtain ⟨c,u⟩ := h.splitTop
  have eq := sub_eq_zero.mp (u.empty (by omega))
  rw [Nat.cast_zero,z0,mul_one] at eq
  have cn : c ≠ 0 := by intro e; exact ne (by rw [eq,e,k0])
  rw [eq,kstar,mk,show K (conj c) = K (conj c)*1 by rw [mul_one],mk,one,mul_one,mul_conj,ofReal_re]
  exact normSq_pos.mpr cn

private theorem pivPD (g : RealM M) (one : M 1 = 1) :
    PD n M ↔ ∀ i ≤ n, 0 < (row M i).h := by
  constructor
  · intro pd j l
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have o := valid g one j (fun i b => ih i b (by omega))
      unfold ok at o
      have pos := pd _ (o.a.up le_rfl (by omega)) o.ne
      have eq := o.norm
      unfold ip at eq
      rw [eq,ofReal_re] at pos; exact pos
  · intro pos
    induction n with
    | zero => exact pdZero one
    | succ j ih =>
      have o := valid g one (j+1) (fun i b => pos i (by omega))
      unfold ok at o
      exact o.promote g (pos _ le_rfl) (ih (fun i b => pos i (by omega)))

public theorem pdOrbit (g : RealM M) (one : M 1 = 1) (mom : Moments n C z M) :
    PD (n+1) M ↔
      ∃ s : ℕ → ℝ × ℝ, s 0 = (1,0) ∧ s 1 = (-z,-(M (Z 1)).im) ∧
        (∀ i ≤ n, len2 (s (i+1)) < 1) ∧
        ∀ i < n, let u := s i
                 let v := s (i+1)
                 let a := linearRate C n i / (1 - len2 v)
                 s (i+2) = (u.1+a*v.2, u.2-a*v.1) :=
  (pivPD g one).trans (pivot_positive _ _ _ _ _ _ (table g one mom))

end
end Cubic
