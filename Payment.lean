module

public import LogSeed

@[expose] public section

open Real OneWindow Collision Metric Finset DegreeLaw
open Balanced (Geometry)
noncomputable section
namespace Soft
variable {m : ℕ} {a h : Fin m → ℝ} {g : Geometry (Fin m)} {q l γ K ρ B : ℝ} {n : ℕ}
theorem atSite {r x s h : ℝ} (pr : 0 < r) (ph : 0 ≤ h) (le : h ≤ r) :
    r/(r+DegreeLaw.arc s x)^2 ≤ 2*gainAt r (s-x+h) := by
  have eq : gainAt r (DegreeLaw.center (s-x)+h) = gainAt r (s-x+h) := by
    unfold gainAt Balanced.chord DegreeLaw.center
    rw [add_right_comm,cos_add_int_mul_two_pi]
  rw [←eq];exact gainFloor pr ph le
theorem allGain (ph : ∀ i, 0 ≤ h i) (le : ∀ i,h i ≤ g.r i)
    (link : ∀ s i,g.d s i = g.r i+DegreeLaw.arc s (a i))
    (pq : 0 < q) (sq : q ≤ 1) (s : ℝ) :
    (q^m/2)*OneWindow.H g s ≤ gains a h g.r q s := by
  unfold OneWindow.H Balanced.density gains;rw [mul_sum]
  apply sum_le_sum;intro i _
  rw [link]
  have p := (g.circ i).pos
  have v := atSite (s:=s) (x:=a i) p (ph i) (le i)
  have w := pow_le_pow_of_le_one pq.le sq (Nat.le_of_lt i.isLt)
  have t := mul_le_mul w v (div_nonneg p.le (sq_nonneg _)) (pow_nonneg pq.le _)
  linarith only [t]
def subsidy (m : ℕ) (l q : ℝ) := l*(q^m/2)
def spend (n : ℕ) (K ρ l γ : ℝ) := K*fade n K ρ l γ
theorem funded (ph : ∀ i, 0 ≤ h i) (le : ∀ i,h i ≤ g.r i)
    (link : ∀ s i,g.d s i = g.r i+DegreeLaw.arc s (a i))
    (pq : 0 < q) (sq : q ≤ 1) (pl : 0 < l) (pk : 1 ≤ K) (s : ℝ) :
    fade n K ρ (subsidy m l q) γ*K*OneWindow.H g s ≤ spend n K ρ l γ*gains a h g.r q s := by
  have kp := zero_lt_one.trans_le pk
  have v := mul_le_mul_of_nonneg_left (allGain ph le link pq sq s)
    (show 0 ≤ spend n K ρ l γ by unfold spend fade;positivity)
  unfold spend fade subsidy at *;linarith only [v]
theorem taxBound (pq : 0 < q) (sq : q ≤ 1) (pl : 0 < l) (pk : 1 ≤ K)
    (pg : 0 < γ) (pr : 0 ≤ ρ) (bp : 0 < B) (big : K*l*m*exp (γ*K) ≤ B) (bg : 1/γ ≤ B) :
    spend n K ρ l γ*charge q m ≤ B*exp (-(n*ρ/B)) := by
  have kp := zero_lt_one.trans_le pk
  have mk : charge q m ≤ (m:ℝ) := by
    have hh (i : Fin m) : q^i.val*(1/2:ℝ) ≤ 1 := by linarith [pow_le_one₀ pq.le sq (n:=i.val)]
    simpa [charge] using sum_le_sum (s:=univ) (fun i _ => hh i)
  have le : n*ρ/B ≤ γ*max K (n*ρ) := by
    have c := (div_le_iff₀ pg).mp bg
    rw [div_le_iff₀ bp]
    have := mul_le_mul_of_nonneg_left c (show 0 ≤ (n:ℝ)*ρ by positivity)
    linarith only [this,mul_le_mul_of_nonneg_left (le_max_right K (n*ρ)) (mul_pos pg bp).le]
  apply (mul_le_mul_of_nonneg_left mk (show 0 ≤ spend n K ρ l γ by unfold spend fade;positivity)).trans
  apply le_trans _ (mul_le_mul big (Real.exp_le_exp.mpr (neg_le_neg le)) (exp_pos _).le bp.le)
  unfold spend fade
  rw [show -(γ*(max K (n*ρ)-K))=γ*K+ -(γ*max K (n*ρ)) by ring,exp_add]
  exact le_of_eq (by ring)
end Soft
