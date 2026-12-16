module

public import Header

@[expose] public section

open Finset
noncomputable section
namespace Collision

def next (M : ℝ) (p : ℕ) (u : ℝ) := 8 * M*u*(1+M*u)^p + u + 1
def trials (M : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 16
  | k+1 => next M p (trials M p k)

theorem trials_ge {M : ℝ} (hm : 1 ≤ M) (p k : ℕ) : 16 ≤ trials M p k := by
  induction k with
  | zero => simp [trials]
  | succ k ih =>
    have : 0 < trials M p k := by linarith
    have : 0 < M := by linarith
    rw [trials,next]
    linarith [show 0 ≤ 8*M*trials M p k*(1+M*trials M p k)^p by positivity]

theorem trials_increase {M : ℝ} (hm : 1 ≤ M) (p : ℕ) : StrictMono (trials M p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp : 0 < M := by linarith
  have : 0 < trials M p k := by linarith [trials_ge hm p k]
  rw [trials,next]
  linarith [show 0 ≤ 8*M*trials M p k*(1+M*trials M p k)^p by positivity]

/-- Every pair is represented by its separation d, smaller radius a and larger radius b.
The comparison hypothesis follows from the mass defining the radii. -/
theorem common_shift (M : ℝ) (hm : 1 ≤ M) (p N : ℕ) (a b d : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i, 0 ≤ d i)
    (compare : ∀ i, b i/a i ≤ (1+d i/b i)^p) :
    ∃ L, 16 ≤ L ∧ L ≤ trials M p N ∧
      ∀ i, d i ≤ L*a i/8 ∨ M*L*b i < d i := by
  classical
  by_contra! h
  have bad (k : Fin (N+1)) : ∃ i, trials M p k.val * a i / 8 < d i ∧ d i ≤ M*trials M p k.val*b i := by
    exact h _ (trials_ge hm p _) ((trials_increase hm p).monotone (by omega))
  choose f H using bad
  have exclude (k l : Fin (N+1)) (lt : k < l) : f k ≠ f l := by
    intro eq
    let u := trials M p k.val
    let i := f k
    have ai := ha i
    have bi := ai.trans_le (hab i)
    have mp : 0 < M := by linarith
    have up : 0 < u := by unfold u; linarith [trials_ge hm p k.val]
    have di : d i ≤ M*u*b i := (H k).2
    have den : d i/b i ≤ M*u := (div_le_iff₀ bi).mpr di
    have ratio : b i/a i ≤ (1+M*u)^p := (compare i).trans
      (pow_le_pow_left₀ (by have := hd i; positivity) (by linarith) p)
    have lim := (div_le_iff₀ ai).mp ratio
    have big : 8*M*u*(1+M*u)^p ≤ trials M p l.val := by
      apply le_trans _ ((trials_increase hm p).monotone (show k.val+1 ≤ l.val by exact lt))
      rw [trials,next]
      change _ ≤ 8*M*u*(1+M*u)^p+u+1
      linarith
    have lo := (H l).1
    rw [←eq] at lo
    change trials M p l.val * a i / 8 < d i at lo
    linarith only [lo,di,mul_le_mul_of_nonneg_left lim (mul_pos mp up).le,
      mul_le_mul_of_nonneg_right big ai.le]
  obtain ⟨k,l,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases ne.lt_or_gt with q|q
  · exact exclude k l q eq
  · exact exclude l k q eq.symm

/-- Sign of the normalized one-shift correction in the colliding limit. -/
theorem fixed_fails (z : ℝ) (lo : 3/2 ≤ z) (hi : z ≤ 8/5) :
    1 + 6*(z-3)/(z^2+(z-3)^2) < 0 := by
  have hz : 0 < z := by linarith
  have hp : 0 < z^2+(z-3)^2 := by positivity
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hp]
  nlinarith
end Collision
