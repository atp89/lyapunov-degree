module
public import Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section

-- X = m L², U = d L³, W = sqrt(m³) L³.
private theorem scaledUpper (X U W C : ℝ)
    (hx : 0 ≤ X) (hu : 0 < U) (hw : 0 ≤ W) (hc : 1 ≤ C) (rel : W^2 = X^3)
    (gap : U*(U+2*W) ≤ C*(1+X)) :
    U^2*(1+X) ≤ 4*C^2 := by
  have cp : 0 < C := by linarith
  by_cases sm : X ≤ 1
  · have g : U^2 ≤ C*2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left (show 1+X ≤ 2 by linarith) (sq_nonneg U),
      g,show C ≤ C^2 by nlinarith]
  · have g : U*W ≤ C*X := by nlinarith
    have q := pow_le_pow_left₀ (show 0 ≤ U*W by positivity) g 2
    rw [mul_pow,mul_pow,rel] at q
    have r : U^2*X ≤ C^2 := by
      apply le_of_mul_le_mul_right _ (show 0 < X^2 by exact sq_pos_of_pos (by linarith))
      linarith only [q]
    nlinarith only [r,mul_le_mul_of_nonneg_left (show 1 ≤ X by linarith) (sq_nonneg U),sq_nonneg C]

private theorem scaledLower (X U W c : ℝ)
    (hx : 0 ≤ X) (hu : 0 < U) (_hw : 0 ≤ W) (hc : 0 < c) (hc1 : c ≤ 1)
    (rel : W^2 = X^3) (gap : c*(1+X) ≤ U*(U+2*W)) :
    (c/4)^2 ≤ U^2*(1+X) := by
  by_contra! h
  have little : U^2 < c/4 := by nlinarith [mul_nonneg (sq_nonneg U) hx]
  have g : U*W ≤ (c/4)*(1+X) := by
    by_contra! big
    have f := pow_le_pow_left₀ (show 0 ≤ c/4*(1+X) by positivity) big.le 2
    rw [mul_pow,mul_pow,rel] at f
    have t := mul_lt_mul_of_pos_right h (show 0 < (1+X)^2 by positivity)
    have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (show X ≤ 1+X by linarith) 3) (sq_nonneg U)
    linarith only [t,f,z]
  nlinarith

private theorem toUpper (X U n R : ℝ)
    (hx : 0 ≤ X) (hu : 0 < U) (hn : 0 ≤ n) (hr : 1 ≤ R)
    (hi : n ≤ 32*(1+X)) (size : U^2*(1+X) ≤ R) :
    U^10*n^8 ≤ (32:ℝ)^8*16*R^5*(U^2+X^3) := by
  have rp : 0 < R := by linarith
  have part : U^2*(1+X)^4 ≤ 16*R*(U^2+X^3) := by
    by_cases sm : X ≤ 1
    · have h := pow_le_pow_left₀ (show 0 ≤ 1+X by positivity) (show 1+X ≤ 2 by linarith) 4
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg U),
        mul_le_mul_of_nonneg_right hr (sq_nonneg U),show 0 ≤ R*X^3 by positivity]
    · have h := pow_le_pow_left₀ (show 0 ≤ 1+X by positivity) (show 1+X ≤ 2*X by linarith) 3
      linarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ (1+X)^3 by positivity),
        mul_le_mul_of_nonneg_left h rp.le,show 0 ≤ R*X^3 by positivity, show 0 ≤ R*U^2 by positivity]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hi 8) (show 0 ≤ U^10 by positivity)
  have f := pow_le_pow_left₀ (show 0 ≤ U^2*(1+X) by positivity) size 4
  calc
    _ ≤ U^10*(32*(1+X))^8 := a
    _ = (32:ℝ)^8*((U^2*(1+X))^4*(U^2*(1+X)^4)) := by ring
    _ ≤ (32:ℝ)^8*(R^4*(16*R*(U^2+X^3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul f part (by positivity) (by positivity)) (by norm_num)
    _ = _ := by ring

private theorem toLower (X U n r : ℝ) (hx : 0 ≤ X) (hu : 0 < U)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (lo : 1+X ≤ n) (size : r ≤ U^2*(1+X)) :
    r^5/2*(U^2+X^3) ≤ U^10*n^8 := by
  have part : r/2*(U^2+X^3) ≤ U^2*(1+X)^4 := by
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+X by linarith) 4
    have f := mul_le_mul size (pow_le_pow_left₀ hx (show X ≤ 1+X by linarith) 3)
      (by positivity) (by positivity)
    linarith only [f,mul_le_mul_of_nonneg_left q (sq_nonneg U),mul_le_mul_of_nonneg_right hr1 (sq_nonneg U)]
  calc
    _ = r^4*(r/2*(U^2+X^3)) := by ring
    _ ≤ (U^2*(1+X))^4*(U^2*(1+X)^4) :=
      mul_le_mul (pow_le_pow_left₀ hr.le size 4) part (by positivity) (by positivity)
    _ = U^10*(1+X)^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 8) (by positivity)


private theorem upperRescale (m a l : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (hu : a ≤ 1) (hl : 0 < l) :
    (m+1500/(a*l^2))*(1000000/(a*l^4))*l^6 ≤ (1500000000/a^2)*(1+m*l^2) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ m*l^2 by positivity),
    show 0 ≤ m*l^2 by positivity]

private theorem lowerRescale (m a : ℝ) (L : ℕ) (hm : 0 ≤ m) (ha : 0 < a) (hu : a ≤ 1)
    (hl : (0:ℝ) < L) :
    (a^7/(16384^2*1024))*(1+m*(L:ℝ)^2) ≤
      ((m+offset a L)*liftSize a L/4)*(L:ℝ)^6 := by
  have cmp : a^3 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le hu 3
  unfold liftSize offset
  field_simp
  linarith only [mul_le_mul_of_nonneg_right cmp (show 0 ≤ m*(L:ℝ)^2 by positivity),
    show 0 ≤ m*(L:ℝ)^2 by positivity]

set_option maxHeartbeats 1300000 in
/-- Two-sided threshold law for the recurrence alone. A positive signed orbit
is possible only below the upper bound. Below the lower bound it always exists.
The constants can be fixed before choosing m, N and d. -/
public theorem power_law (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ (N : ℕ) (m C w d : ℝ), 40 ≤ N → 0 ≤ m → 2*a ≤ 1-m → a ≤ (1-m)^3 →
      0 < C → C^2 = 4*(1-m)^3 → 0 ≤ w → w^2 = m^3 → 0 < d →
      (let o := Orbit N (linearRate C N) (w+d)
       (o → d^10*(N:ℝ)^8 ≤ hi*(d^2+m^3)) ∧
       (¬o → lo*(d^2+m^3) ≤ d^10*(N:ℝ)^8)) := by
  let c := a^7/(16384^2*1024)
  let K := 1500000000/a^2
  let r := (c/4)^2
  let R := 4*K^2
  have cp : 0 < c := by unfold c; positivity
  have cu : c ≤ 1 := by
    have := pow_le_pow_left₀ ha.le ha1 7
    unfold c; norm_num at this ⊢; linarith
  have kp : 1 ≤ K := by
    unfold K; rw [le_div_iff₀ (by positivity)]; nlinarith
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ 1 := by unfold r; nlinarith
  have Rlo : 1 ≤ R := by unfold R; nlinarith
  have Rp : 0 < R := by linarith
  refine ⟨r^5/2,32^8*16*R^5,by positivity,by positivity,?_⟩
  intro N m C w d hN hm margin floorQ hC rel hw hw2 hd
  obtain ⟨L,bal⟩ := balance_exists N m hN hm (by linarith)
  have pl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by decide : 0 < 2) bal.1)
  let X := m*(L:ℝ)^2
  let U := d*(L:ℝ)^3
  let W := w*(L:ℝ)^3
  let n := (N:ℝ)/(L:ℝ)^3
  have hx : 0 ≤ X := by unfold X; positivity
  have up : 0 < U := by unfold U; positivity
  have wp : 0 ≤ W := by unfold W; positivity
  have eq : W^2 = X^3 := by unfold W X; rw [mul_pow,hw2]; ring
  have nlo : 1+X ≤ n := by
    unfold n X; rw [le_div_iff₀ (by positivity)]; linarith only [bal.2.1]
  have nhi : n ≤ 32*(1+X) := by
    unfold n X; rw [div_le_iff₀ (by positivity)]; linarith only [bal.2.2]
  have scale1 : U*(U+2*W) = ((w+d)^2-m^3)*(L:ℝ)^6 := by
    unfold U W; rw [←hw2]; ring
  have scale2 : U^2+X^3 = (d^2+m^3)*(L:ℝ)^6 := by unfold X U; ring
  have scale3 : U^10*n^8 = (d^10*(N:ℝ)^8)*(L:ℝ)^6 := by
    unfold U n; field_simp
  have lp : 0 < (L:ℝ)^6 := by positivity
  have hz : 0 < w+d := by linarith
  constructor
  · intro o
    have g := cubic_upper N L m a C _ bal hm ha margin hC rel hz o
    have scaled : U*(U+2*W) ≤ K*(1+X) := by
      rw [scale1]
      exact (mul_le_mul_of_nonneg_right g lp.le).trans (upperRescale m a L hm ha ha1 pl)
    have t := toUpper X U n R hx up (by linarith) Rlo nhi (scaledUpper X U W K hx up wp kp eq scaled)
    rw [scale2,scale3,← mul_assoc] at t
    exact le_of_mul_le_mul_right t lp
  · intro no
    have large : m^3+(m+offset a L)*liftSize a L/4 < (w+d)^2 :=
      lt_of_not_ge (fun g => no (cubic_lower N L m a C _ bal hm ha margin floorQ hC rel hz g))
    have scaled : c*(1+X) ≤ U*(U+2*W) := by
      rw [scale1]
      apply (lowerRescale m a L hm ha ha1 pl).trans
      exact mul_le_mul_of_nonneg_right (by linarith) lp.le
    have t := toLower X U n r hx up rp ru nlo (scaledLower X U W c hx up wp cp cu eq scaled)
    rw [scale2,scale3,← mul_assoc] at t
    exact le_of_mul_le_mul_right t lp

end
end Cubic

