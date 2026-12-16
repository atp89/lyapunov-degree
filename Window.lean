module
public import ChainCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Cubic
open Finset
noncomputable section

private def parab (l : ℝ) (i : ℕ) := (i:ℝ)*(l+1-i)
private def bump (l : ℝ) (i : ℕ) := (parab l i)^4

private theorem area_sum (l : ℝ) (n : ℕ) :
    6 * (∑ i ∈ range n, parab l (i+1)) = n*(n+1:ℝ)*(3*l+2-2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    simp only [parab,Nat.cast_succ]; ring

private theorem mass (n : ℕ) :
    (n:ℝ)^9 ≤ 1296 * ∑ i ∈ range n, bump n (i+1) := by
  have pt (i : ℕ) (_hi : i ∈ range n) :
      24*(n:ℝ)^6 * parab n (i+1) ≤ 1296*bump n (i+1) + 3*(n:ℝ)^8 := by
    let x := parab n (i+1)
    have h := mul_nonneg (sq_nonneg (6*x-(n:ℝ)^2))
      (add_nonneg (sq_nonneg (6*x+(n:ℝ)^2)) (show (0:ℝ) ≤ 2*(n:ℝ)^4 by positivity))
    change 24*(n:ℝ)^6 * x ≤ 1296*x^4 + 3*(n:ℝ)^8
    linarith only [h]
  have sum := sum_le_sum pt
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at sum
  have extra : 0 ≤ (n:ℝ)^6 * (3*(n:ℝ)^2+2*n) := by positivity
  linarith only [sum,extra,congrArg (fun x : ℝ => 4*(n:ℝ)^6*x) (area_sum n n),
    show (0:ℝ) ≤ (n:ℝ)^6 * (3*(n:ℝ)^2+2*n) by positivity]

set_option maxHeartbeats 850000 in
private theorem curvature (q l d H : ℝ)
    (h1 : 1 ≤ l) (lo : l ≤ q) (hi : q ≤ l^2)
    (dd : d^2 ≤ l^2) (h : 0 ≤ H) (cap : H*l^2 ≤ 8) :
    (( (q-1-d)^4 - 2*q^4 + (q-1+d)^4)/2 + q^4*H)^2 ≤
      1024*l^4*q^4 := by
  have lp : 0 < l := by linarith
  have qp : 1 ≤ q := by linarith
  have q2 : 1 ≤ q^2 := by nlinarith
  have l2 : 1 ≤ l^2 := by nlinarith
  let R := l^2*q^2
  have a : q^2 ≤ R := by unfold R; nlinarith [mul_le_mul_of_nonneg_right l2 (sq_nonneg q)]
  have b : q^3 ≤ R := by unfold R; linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg q)]
  have c : (q-1)^2*d^2 ≤ R := by
    unfold R; rw [mul_comm (l^2)]
    exact mul_le_mul (by nlinarith) dd (sq_nonneg _) (sq_nonneg _)
  have f : d^4 ≤ R := by
    have le : d^2 ≤ q^2 := dd.trans (by nlinarith)
    unfold R; linarith only [mul_le_mul dd le (sq_nonneg _) (sq_nonneg _)]
  have g : q^4*H ≤ 8*R := by
    have q4 : q^2 ≤ (l^2)^2 := by nlinarith
    have t : H*q^2 ≤ 8*l^2 := by
      linarith only [mul_le_mul_of_nonneg_left q4 h,mul_le_mul_of_nonneg_right cap (sq_nonneg l)]
    unfold R; linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg q)]
  let Y := ((q-1-d)^4 - 2*q^4 + (q-1+d)^4)/2 + q^4*H
  have ab : -32*R ≤ Y ∧ Y ≤ 32*R := by
    unfold Y
    constructor
    · linarith only [a,b,qp,q2,show q ≤ q^2 by nlinarith,
        show 0 ≤ (q-1)^2*d^2 by positivity,show 0 ≤ d^4 by positivity,show 0 ≤ q^4*H by positivity]
    · linarith only [a,c,f,g,qp,q2,show 0 ≤ q^3 from pow_nonneg (by linarith) _]
  have e := mul_nonneg (sub_nonneg.mpr ab.2) (sub_nonneg.mpr ab.1)
  change Y^2 ≤ _
  rw [show 1024*l^4*q^4 = 1024 * R^2 by unfold R; ring]
  linarith only [e]


private theorem q_bounds (L i : ℕ) (hi : i < L) :
    (L:ℝ) ≤ parab L (i+1) ∧ parab L (i+1) ≤ (L:ℝ)^2 ∧
    ((L:ℝ)+1-2*(i+1:ℝ))^2 ≤ (L:ℝ)^2 := by
  have a : (i:ℝ)+1 ≤ L := by exact_mod_cast hi
  have b : 0 ≤ (i:ℝ) := by positivity
  simp only [parab, Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith [mul_le_mul a (show (L:ℝ)+1-(i+1) ≤ L by linarith) (by linarith) (by linarith)]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ 2*(i:ℝ)+1 by linarith)
      (show (0:ℝ) ≤ 2*(L:ℝ)-2*i-1 by linarith)]

private theorem chargeCost (L i : ℕ) (hi : i < L) (H k : ℝ)
    (hH : 0 ≤ H) (cap : H*(L:ℝ)^2 ≤ 8) (hk : 0 < k) :
    (charge (bump L) (fun _ => H) i)^2/(2*k*bump L (i+1)) ≤ 512*(L:ℝ)^4/k := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨a,b,c⟩ := q_bounds L i hi
  have pp : 0 < parab L (i+1) := by linarith
  have aux := curvature _ _ _ _ hl a b c hH cap
  have eq : charge (bump L) (fun _ => H) i =
      ((parab L (i+1)-1-((L:ℝ)+1-2*(i+1:ℝ)))^4-2*(parab L (i+1))^4+
        (parab L (i+1)-1+((L:ℝ)+1-2*(i+1:ℝ)))^4)/2 + (parab L (i+1))^4*H := by
    have e1 : parab L i = parab L (i+1)-1-((L:ℝ)+1-2*(i+1:ℝ)) := by
      unfold parab; push_cast; ring
    have e2 : parab L (i+2) = parab L (i+1)-1+((L:ℝ)+1-2*(i+1:ℝ)) := by
      unfold parab; push_cast; ring
    simp only [charge,bump,e1,e2]
  rw [← eq] at aux
  unfold bump at aux ⊢
  rw [div_le_div_iff₀ (by positivity) hk]
  linarith only [mul_le_mul_of_nonneg_right aux hk.le]

private theorem budgetScalar (l k H m S : ℝ) (hl : 1 ≤ l)
    (hk : 0 < k) (ku : k ≤ 1) (hm : H*m*l^4 ≤ 8) (ms : l^9 ≤ 1296*S) :
    (l^4+l^4)/2 + (l*(512*l^4/k) + S*H*m) ≤ S*(1000000/(k*l^4)) := by
  have lp : 0 < l := by linarith
  have sp : 0 ≤ S := by linarith only [ms,show 0 ≤ l^9 by positivity]
  have h : k*l^8 ≤ l^9 := by
    linarith only [mul_le_mul_of_nonneg_right (ku.trans hl) (show 0 ≤ l^8 by positivity)]
  have t := mul_le_mul_of_nonneg_right hm (mul_nonneg sp hk.le)
  field_simp
  linarith only [h,ms,t,mul_le_mul_of_nonneg_left ku sp,sp]

/-- Every length-L window whose squared coefficients lie above the given
linear drift floor satisfies a uniform bound without test-weight hypotheses. -/
public theorem window_bound (N p L : ℕ) (c : ℕ → ℝ) (z m k H : ℝ)
    (len : 0 < L) (fits : p + L ≤ N)
    (hc : ∀ i < N, 0 < c i) (hz : 0 < z)
    (hm : 0 ≤ m) (hm1 : m < 1) (hk : 0 < k)
    (hh : 0 ≤ H) (hu : H ≤ 1) (floorK : k ≤ (1-H)*(1-m))
    (cap : H*(L:ℝ)^2 ≤ 8) (mh : H*m*(L:ℝ)^4 ≤ 8)
    (data : ∀ i < L, 4*(1-H)*(1-m)^3 ≤ (c (p+i))^2)
    (orb : Orbit N c z) :
    z^2 - m^3 ≤ (m+1500/(k*(L:ℝ)^2))*(1000000/(k*(L:ℝ)^4)) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast len
  have kl : k ≤ 1 := by nlinarith
  have lp : (0:ℝ) < L := by linarith
  apply block_bound N p L c (bump L) (fun _ => H) _ _ k _ _ len fits hc hz hm hm1 hk
    (by positivity) (by positivity) _ _ _ _ _ _ orb
  · field_simp; norm_num
  · simp [bump,parab]
  · simp [bump,parab]
  · intro i hi
    have h := (q_bounds L i hi).1
    exact pow_pos (by linarith : 0 < parab L (i+1)) _
  · exact fun i hi => ⟨hh,hu,floorK,data i hi⟩
  · have t := sum_le_sum (s := range L) (fun i hi =>
      chargeCost L i (mem_range.mp hi) H k hh cap hk)
    rw [sum_const,card_range,nsmul_eq_mul] at t
    have end1 : bump L 1 = (L:ℝ)^4 := by unfold bump parab; push_cast; ring
    have end2 : bump L L = (L:ℝ)^4 := by unfold bump parab; ring
    rw [end1,end2,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul]
    exact (add_le_add le_rfl (add_le_add t le_rfl)).trans (budgetScalar L k H m _ hl hk kl mh (mass L))

end
end Cubic
