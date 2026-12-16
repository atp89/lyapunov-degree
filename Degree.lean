module

public import Inversion
public import Rays

@[expose] public section

open Real
noncomputable section
namespace Collision
/-- Precisely the two open analytic estimates, in ray coordinates.
No condition of monotonicity on the feasible degrees is imposed. -/
def Estimates (G : ℝ → ℝ) (s d B : ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → Hom G (2*n) false →
      exp (-(B*(n*s))) / B ≤ n*d) ∧
  (∀ n : ℕ, 0 < n → B*exp (-(n*s/B)) < n*d →
      Hom G (2*n) true)

theorem conditional_degree (G : ℝ → ℝ) (s d B : ℝ)
    (floorG : ∃ M, ∀ t, M ≤ G t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hb : 1 ≤ B) (bounds : Estimates G s d B) :
    ∃ D, Cert G D ∧ (∀ j, Cert G j → D ≤ j) ∧
      scale s d ≤ B * D ∧ (D:ℝ) ≤ (4*B+4)*scale s d := by
  classical
  have bp : 0 < B := by linarith
  have sp : 0 < scale s d := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (base hs hd)) (by positivity : 0 ≤ d+s)
  let y := 2*B*scale s d
  let k := ⌈y⌉₊
  have y0 : 0 < y := by unfold y; positivity
  have ky : y ≤ (k:ℝ) := Nat.le_ceil y
  have kp : 0 < k := by exact_mod_cast (show (0:ℝ) < k from y0.trans_le ky)
  have ex := homogeneous (by omega : 0 < 2*k) (bounds.2 k kp (upper hb hs hd ky))
  have witness : ∃ D, Cert G D := ⟨_,ex⟩
  let D := Nat.find witness
  have cert : Cert G D := Nat.find_spec witness
  refine ⟨D,cert,fun j c => Nat.find_min' witness c,?_,?_⟩
  · obtain ⟨n,np,eq,p⟩ := leading_form floorG cert
    have e := lower hb hs hd (by positivity : (0:ℝ) ≤ n) (bounds.1 n np p)
    rw [eq]
    push_cast
    linarith
  · have de : D ≤ 2*k := Nat.find_min' witness ex
    have le : (D:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast de
    have cap : (k:ℝ) < y+1 := Nat.ceil_lt_add_one y0.le
    have one : 1 ≤ 2*scale s d := by
      nlinarith [base hs hd,mul_le_mul_of_nonneg_left (show d+s ≤ 2 by linarith) sp.le]
    unfold y at cap
    linarith
end Collision
