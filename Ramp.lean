module
public import Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Cubic
noncomputable section

private theorem splitRad (u s v z T x : ℝ)
    (l : (T/2-x)^2 ≤ u*s-z^2) (r : (T/2+x)^2 ≤ s*v-z^2) :
    z^2 ≤ u*s ∧ z^2 ≤ s*v ∧ T ≤ Real.sqrt (u*s-z^2) + Real.sqrt (s*v-z^2) := by
  have aux (a b : ℝ) (h : a^2 ≤ b) : a ≤ Real.sqrt b := by
    exact (le_abs_self a).trans ((Real.sqrt_sq_eq_abs _).ge.trans (Real.sqrt_le_sqrt h))
  exact ⟨by linarith only [l,sq_nonneg (T/2-x)],by linarith only [r,sq_nonneg (T/2+x)],
    by linarith only [aux _ _ l,aux _ _ r]⟩

set_option maxHeartbeats 850000 in
private theorem baseCost (m e D a s z : ℝ)
    (hm : 0 ≤ m) (_hm1 : m < 1) (he : 0 < e) (hd : 0 < D) (ha : 0 < a)
    (hs : m+e ≤ s) (hu : s ≤ m+2*e) (room : m+2*e ≤ 1-a)
    (cost : 48*e^2 ≤ a^2*D) (gap : z^2 ≤ m^3+(m+e)*D/4) :
    (1-m)^3*s^2/(1-s)^2 ≤ s^2-z^2 + D*s/2 := by
  have ps : 0 < s := by linarith
  have ls : s < 1 := by linarith
  have f : (m^3-s^2)*(1-s)^2+(1-m)^3*s^2 =
      (s-m)^2*(m*(1-s^2)+(1-m)*s*(2-s)) := by ring
  have g : m*(1-s^2)+(1-m)*s*(2-s) ≤ 3*s := by
    have := mul_nonneg (by linarith : 0 ≤ 1-m) (sq_nonneg s)
    nlinarith only [this,mul_nonneg hm (sq_nonneg s),mul_nonneg hm ps.le,hs,he]
  have u : (s-m)^2*(m*(1-s^2)+(1-m)*s*(2-s)) ≤ D*s*(1-s)^2/4 := by
    calc
      _ ≤ (s-m)^2 * (3*s) := mul_le_mul_of_nonneg_left g (sq_nonneg _)
      _ ≤ (4*e^2) * (3*s) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ D*s*a^2/4 := by linarith only [mul_le_mul_of_nonneg_right cost ps.le]
      _ ≤ _ := by
        have sq : a^2 ≤ (1-s)^2 := by nlinarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity)) (by norm_num)
  have zg : z^2 ≤ m^3+s*D/4 := by nlinarith only [gap,mul_le_mul_of_nonneg_right hs hd.le]
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr ls) _)]
  linarith only [f,u,mul_le_mul_of_nonneg_right zg (sq_nonneg (1-s))]

private theorem flat (u s v c z m D : ℝ)
    (hs : 0 < s) (hu : s < 1) (hd : 0 < D)
    (prev : s ≤ u) (nxt : s ≤ v)
    (coef : c^2*s + 4*D ≤ 4*(1-m)^3*s)
    (base : (1-m)^3*s^2/(1-s)^2 ≤ s^2-z^2+D*s/2) :
    z^2 ≤ u*s ∧ z^2 ≤ s*v ∧ c*s/(1-s) ≤ Real.sqrt (u*s-z^2)+Real.sqrt (s*v-z^2) := by
  have den := pow_pos (sub_pos.mpr hu) 2
  have b := (div_le_iff₀ den).mp base
  have pt : (c*s/(1-s)/2)^2 ≤ s^2-z^2 := by
    rw [div_pow,div_pow,mul_pow,div_div,div_le_iff₀ (by positivity)]
    linarith only [b,mul_le_mul_of_nonneg_right coef hs.le,
      mul_le_mul_of_nonneg_left (show (1-s)^2 ≤ 1 by nlinarith) (show 0 ≤ D*s by positivity),
      mul_pos hd hs]
  apply splitRad _ _ _ _ _ 0 <;> simp only [sub_zero,add_zero] <;> nlinarith

set_option maxHeartbeats 900000 in
private theorem curved (u s v c z m a D j : ℝ)
    (hs : 0 < s) (hu : s < 1) (hd : 0 < D) (ha : 0 < a)
    (floorQ : a ≤ (1-m)^3) (coef : c^2 ≤ 4*(1-m)^3)
    (small : 4*D*j^2 ≤ a*s)
    (prev : s+D-2*D*j ≤ u) (nxt : s+D+2*D*j ≤ v)
    (base : (1-m)^3*s^2/(1-s)^2 ≤ s^2-z^2+D*s/2) :
    z^2 ≤ u*s ∧ z^2 ≤ s*v ∧ c*s/(1-s) ≤ Real.sqrt (u*s-z^2)+Real.sqrt (s*v-z^2) := by
  let T := 2*Real.sqrt ((1-m)^3)*s/(1-s)
  have hp := sub_pos.mpr hu
  have hq := ha.trans_le floorQ
  have hpT : 0 < T := by unfold T; positivity
  have cmp : c*s/(1-s) ≤ T := by
    have le : c ≤ 2*Real.sqrt ((1-m)^3) := by
      nlinarith only [coef,Real.sq_sqrt hq.le,Real.sqrt_nonneg ((1-m)^3)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le hs.le) hp.le
  have T2 : T^2 = 4*((1-m)^3*s^2/(1-s)^2) := by
    unfold T
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hq.le]
    ring
  let x := 2*s*D*j/T
  have cross : T*x = 2*s*D*j := by unfold x; field_simp
  have low : 4*a*s^2 ≤ T^2 := by
    rw [T2,← mul_div_assoc,le_div_iff₀ (pow_pos hp _)]
    linarith only [mul_le_mul_of_nonneg_right floorQ (sq_nonneg s),
      mul_le_mul_of_nonneg_left (show (1-s)^2 ≤ 1 by nlinarith) (show 0 ≤ a*s^2 by positivity)]
  have err : x^2 ≤ D*s/4 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpT)
    rw [← mul_pow,cross]
    linarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ D*s by positivity),
      mul_le_mul_of_nonneg_left small (show 0 ≤ D*s^2 by positivity)]
  have b : T^2/4 ≤ s^2-z^2+D*s/2 := by linarith only [T2,base]
  have l : (T/2-x)^2 ≤ u*s-z^2 := by
    linarith only [err,b,cross,mul_le_mul_of_nonneg_right prev hs.le,mul_pos hd hs]
  have r : (T/2+x)^2 ≤ s*v-z^2 := by
    linarith only [err,b,cross,mul_le_mul_of_nonneg_left nxt hs.le,mul_pos hd hs]
  obtain ⟨l1,l2,l3⟩ := splitRad _ _ _ _ _ _ l r
  exact ⟨l1,l2,cmp.trans l3⟩


/-- Explicit lower certificate from a constant profile followed by a convex quadratic.
All scalar tests involve the given coefficient sequence and chosen parameters only. -/
public theorem ramp_bound (N B : ℕ) (c : ℕ → ℝ) (z m a e D : ℝ)
    (len : 0 < N) (hz : 0 < z) (hc : ∀ i < N, 0 < c i)
    (hm : 0 ≤ m) (hm1 : m < 1) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 < e) (hd : 0 < D)
    (floorQ : a ≤ (1-m)^3) (room : m+2*e ≤ 1-a)
    (cost : 48*e^2 ≤ a^2*D) (width : 4*D*((N+1-B : ℕ) : ℝ)^2 ≤ a*e)
    (bulk : ∀ i < N, i+1 ≤ B → (c i)^2*(m+e) + 4*D ≤ 4*(1-m)^3*(m+e))
    (top : ∀ i < N, (c i)^2 ≤ 4*(1-m)^3)
    (gap : z^2 ≤ m^3+(m+e)*D/4) : Orbit N c z := by
  let t (j : ℕ) : ℝ := ↑(j-B)
  let f (j : ℕ) := m+e+D*(t j)^2
  let s (j : ℕ) : ℝ := if j = 0 then 1 else f j
  have off (i : ℕ) : s (i+1) = f (i+1) := by simp [s]
  have small (j : ℕ) (hj : j ≤ N+1) : 4*D*(t j)^2 ≤ a*e := by
    have le : t j ≤ t (N+1) := Nat.cast_le.mpr (Nat.sub_le_sub_right hj _)
    have nn : 0 ≤ t j := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn le 2) (by positivity : 0 ≤ 4*D)).trans width
  have bnd (j : ℕ) (hj : j ≤ N+1) : m+e ≤ f j ∧ f j ≤ m+2*e := by
    unfold f
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · linarith only [small j hj, mul_le_mul_of_nonneg_right ha1 he.le,he]
  have low (j : ℕ) (hj : j ≤ N+1) : f j ≤ s j := by
    unfold s
    split
    · linarith only [(bnd j hj).2,room,ha]
    · exact le_rfl
  have localStep (i : ℕ) (hi : i < N) :
      z^2 ≤ s i*s (i+1) ∧ z^2 ≤ s (i+1)*s (i+2) ∧ c i*s (i+1)/(1-s (i+1)) ≤
      Real.sqrt (s i*s (i+1)-z^2)+Real.sqrt (s (i+1)*s (i+2)-z^2) := by
    obtain ⟨hl,hu⟩ := bnd (i+1) (by omega)
    rw [off i]
    have hs : 0 < f (i+1) := by linarith
    have ht : f (i+1) < 1 := by linarith
    have base := baseCost m e D a _ z hm hm1 he hd ha hl hu room cost gap
    have prev := low i (by omega)
    have nxt := low (i+2) (by omega)
    by_cases h : i+1 ≤ B
    · have hflat : f (i+1) = m+e := by simp [f,t,Nat.sub_eq_zero_of_le h]
      apply flat _ _ _ _ _ _ _ hs ht hd _ _ _ base
      · rw [hflat]; exact (bnd i (by omega)).1.trans prev
      · rw [hflat]; exact (bnd (i+2) (by omega)).1.trans nxt
      · rw [hflat]; exact bulk i hi h
    · have back : t (i+1) = t i+1 := by
        unfold t; rw [show i+1-B = i-B+1 by omega,Nat.cast_add,Nat.cast_one]
      have forward : t (i+2) = t (i+1)+1 := by
        unfold t; rw [show i+2-B = i+1-B+1 by omega,Nat.cast_add,Nat.cast_one]
      apply curved _ _ _ _ _ _ _ _ (t (i+1)) hs ht hd ha floorQ (top i hi) _ _ _ base
      · exact (small (i+1) (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      · apply le_trans _ prev
        unfold f; rw [back]; exact le_of_eq (by ring)
      · apply le_trans _ nxt
        unfold f; rw [forward]; exact le_of_eq (by ring)
  apply (orbit_iff N c z hc hz).mpr
  refine ⟨s,by simp [s],?_,fun i hi => (localStep i hi).2.2⟩
  intro i hi
  refine ⟨?_,?_,?_⟩
  · rw [off]; linarith only [(bnd (i+1) (by omega)).1,he,hm]
  · rw [off]; linarith only [(bnd (i+1) (by omega)).2,room,ha]
  · by_cases h : i < N
    · exact (localStep i h).1
    cases i with
    | zero => omega
    | succ i => exact (localStep i (by omega)).2.1

end
end Cubic

