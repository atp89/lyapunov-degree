module
public import Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section

/-- Two qualitative implications sufficient for the degree comparison.
P n is intended to mean that an exact degree 2n certificate exists.
The large multiplier allows the argument to cover all small n as well. -/
@[expose] public def Links (P : ℕ → Prop) (C w d : ℝ) :=
  (∀ n, P n → 0 < n ∧ ¬Orbit (40*n) (linearRate C (40*n)) (w+d)) ∧
  (∀ n, 40 ≤ n → ¬Orbit n (linearRate C n) (w+d/2) → P n)

private theorem big_exists (hi d m : ℝ) (hd : 0 < d) :
    ∃ n : ℕ, 40 ≤ n ∧ hi*((d/2)^2+m^3) < (d/2)^10*(n:ℝ)^8 := by
  obtain ⟨n,h⟩ := exists_nat_gt (hi*((d/2)^2+m^3) / (d/2)^10)
  refine ⟨n+40,by omega,?_⟩
  have sm : (n:ℝ) ≤ ((n+40:ℕ):ℝ)^8 := by
    have one : 1 ≤ ((n+40:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+40 by omega)
    have h1 := pow_le_pow_right₀ one (show 1 ≤ 8 by decide)
    rw [pow_one] at h1
    exact (Nat.cast_le.mpr (by omega : n ≤ n+40)).trans h1
  have g := (div_lt_iff₀ (by positivity : 0 < (d/2)^10)).mp (h.trans_le sm)
  exact g.trans_eq (mul_comm _ _)

set_option maxHeartbeats 850000 in
/-- Uniform minimum bound conditional solely on the two implications in Links.
Neither a regularity assumption on P nor monotonicity in n is needed. -/
public theorem minimum_transfer (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ (P : ℕ → Prop) (m C w d : ℝ), 0 ≤ m → 2*a ≤ 1-m → a ≤ (1-m)^3 →
      0 < C → C^2 = 4*(1-m)^3 → 0 ≤ w → w^2 = m^3 → 0 < d → d ≤ 1 →
      Links P C w d →
      ∃ n : ℕ, P n ∧ (∀ j, P j → n ≤ j) ∧
        lo*(d^2+m^3) ≤ d^10*(2*(n:ℝ))^8 ∧
        d^10*(2*(n:ℝ))^8 ≤ hi*(d^2+m^3) := by
  classical
  obtain ⟨l,h,lp,hp,law⟩ := power_law a ha ha1
  refine ⟨l/20^8,80^8+4^8*2^10*h,by positivity,by positivity,?_⟩
  intro P m C w d hm margin floorQ hC rel hw hw2 hd du tr
  have ex : ∃ n, P n := by
    obtain ⟨n,len,large⟩ := big_exists h d m hd
    refine ⟨n,tr.2 n len ?_⟩
    intro o
    exact (not_le_of_gt large) ((law n m C w (d/2) len hm margin floorQ hC rel hw hw2
      (by positivity)).1 o)
  let n := Nat.find ex
  have hit : P n := Nat.find_spec ex
  have mn : ∀ j, P j → n ≤ j := fun j hj => Nat.find_min' ex hj
  obtain ⟨pos,fail⟩ := tr.1 n hit
  refine ⟨n,hit,mn,?_,?_⟩
  · have g := (law (40*n) m C w d (by omega) hm margin floorQ hC rel hw hw2 hd).2 fail
    push_cast at g
    linarith only [g]
  · have mass : 0 < d^2+m^3 := by positivity
    by_cases sm : n ≤ 40
    · have h1 : 2*(n:ℝ) ≤ 80 := by linarith [show (n:ℝ) ≤ 40 by exact_mod_cast sm]
      have h2 : d^10 ≤ d^2 := pow_le_pow_of_le_one hd.le du (by decide)
      have h3 := mul_le_mul h2 (pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ) by positivity) h1 8)
        (by positivity) (sq_nonneg d)
      linarith only [h3,show 0 ≤ m^3 by positivity,show 0 ≤ h*(d^2+m^3) by positivity]
    · have miss : ¬P (n-1) := fun j => by have := mn _ j; omega
      have o : Orbit (n-1) (linearRate C (n-1)) (w+d/2) := by
        by_contra no
        exact miss (tr.2 (n-1) (by omega) no)
      have t := (law (n-1) m C w (d/2) (by omega) hm margin floorQ hC rel hw hw2 (by positivity)).1 o
      have nl : (n:ℝ) ≤ 2*↑(n-1:ℕ) := by exact_mod_cast (show n ≤ 2*(n-1) by omega)
      have cmp := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ) by positivity)
        (show 2*(n:ℝ) ≤ 4*↑(n-1:ℕ) by linarith) 8
      linarith only [t,mul_le_mul_of_nonneg_left cmp (show 0 ≤ d^10 by positivity),
        show 0 ≤ h*d^2 by positivity,mass]
end
end Cubic

