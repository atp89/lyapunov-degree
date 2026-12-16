module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Chain
noncomputable section
abbrev I := Set.Icc (0:ℝ) 1
variable {ι : Type*}
abbrev Box (ι : Type*) := ι → I

def edge (z : ℝ) (x y : I) := Real.sqrt (x.val*y.val-z^2)
theorem edge_mono (z : ℝ) {x y u v : I} (a : x ≤ u) (b : y ≤ v) :
    edge z x y ≤ edge z u v := by
  apply Real.sqrt_le_sqrt
  exact sub_le_sub (mul_le_mul a b y.property.1 u.property.1) le_rfl

def pack (w c : ℝ) (hw : 0 ≤ w) (hc : 0 < c) : I :=
  ⟨w/(w+c), div_nonneg hw (by linarith), (div_le_one (by linarith : 0 < w+c)).2 (by linarith)⟩

theorem pack_mono {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) (h : x ≤ y) :
    pack x c hx hc ≤ pack y c hy hc := by
  change x/(x+c) ≤ y/(y+c)
  rw [div_le_div_iff₀ (by linarith : 0 < x+c) (by linarith : 0 < y+c)]
  nlinarith [mul_le_mul_of_nonneg_right h hc.le]

end
end Chain

namespace Bridge
-- Pairs encode consecutive complex reflection coefficients.
def norm (u : ℝ × ℝ) := u.1^2 + u.2^2
def dot (u v : ℝ × ℝ) := u.1*v.1+u.2*v.2
def area (u v : ℝ × ℝ) := u.2*v.1-u.1*v.2
def step (u v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (u.1+t*v.2,u.2-t*v.1)

theorem gram (u v : ℝ × ℝ) :
    dot u v ^ 2 + area u v ^ 2 = norm u * norm v := by
  unfold norm dot area
  ring

theorem advance (u v : ℝ × ℝ) (t : ℝ) :
    dot v (step u v t) = dot u v ∧
    area v (step u v t) = t*norm v-area u v := by
  unfold dot area step norm
  constructor <;> ring

-- Propagate through a nonnegative branch of the chain on any finite prefix.
theorem reconstruct (N : ℕ) (r : ℕ → ℝ × ℝ) (x s t : ℕ → ℝ) (lam : ℝ)
    (initial : dot (r 0) (r 1) = -lam ∧ area (r 0) (r 1) = x 1 ∧ norm (r 1) = s 1)
    (recur : ∀ i < N, r (i+2) = step (r i) (r (i+1)) (t (i+1)))
    (pos : ∀ i < N, 0 < s (i+1))
    (chain : ∀ i < N, x (i+1) + x (i+2) = t (i+1)*s (i+1))
    (gramData : ∀ i < N, lam^2 + x (i+2)^2 = s (i+1)*s (i+2)) :
    ∀ i ≤ N, dot (r i) (r (i+1)) = -lam ∧ area (r i) (r (i+1)) = x (i+1) ∧
       norm (r (i+1)) = s (i+1) := by
  intro i
  induction i with
  | zero => intro _; exact initial
  | succ i ih =>
    intro h
    have lt : i < N := h
    obtain ⟨d,a,v⟩ := ih (Nat.le_of_lt lt)
    have m := advance (r i) (r (i+1)) (t (i+1))
    rw [← recur i lt,d,a,v] at m
    have e : area (r (i+1)) (r (i+2)) = x (i+2) := by linarith only [m.2,chain i lt]
    refine ⟨m.1,e,?_⟩
    have g := gram (r (i+1)) (r (i+2))
    rw [m.1,e,v,neg_sq,gramData i lt] at g
    exact mul_left_cancel₀ (pos i lt).ne' g.symm

-- Conversely, replacing every signed area by its absolute value gives the
-- weak local radical inequality, without assuming the signs.
theorem weak_chain (u v w : ℝ × ℝ) (z t : ℝ)
    (d : dot u v = -z) (e : dot v w = -z) (h : w = step u v t) :
    t*norm v ≤ Real.sqrt (norm u * norm v - z^2) +
      Real.sqrt (norm v * norm w - z^2) := by
  have g := gram u v
  have k := gram v w
  rw [d,neg_sq] at g
  rw [e,neg_sq] at k
  rw [←g,←k,add_sub_cancel_left,add_sub_cancel_left,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  have j := (advance u v t).2
  rw [← h] at j
  linarith only [j,le_abs_self (area u v),le_abs_self (area v w)]
end Bridge

namespace Cubic
noncomputable section

/-- Signed reflection recurrence with free initial second coordinate. -/
@[expose] public def Orbit (N : ℕ) (c : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ r : ℕ → ℝ × ℝ, r 0 = (1,0) ∧ (r 1).1 = -z ∧
  (∀ i ≤ N, (r (i+1)).1^2 + (r (i+1)).2^2 < 1) ∧
  ∀ i < N, let u := r i
           let v := r (i+1)
           let t := c i / (1 - (v.1^2 + v.2^2))
           r (i+2) = (u.1+t*v.2, u.2-t*v.1)

/-- The last value as well as all interior values is strictly below one. -/
@[expose] public def Feasible (N : ℕ) (c : ℕ → ℝ) (z : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, s 0 = 1 ∧
  (∀ i ≤ N, 0 < s (i+1) ∧ s (i+1) < 1 ∧ z^2 ≤ s i*s (i+1)) ∧
  ∀ i < N, c i * s (i+1) / (1-s (i+1)) ≤
    Real.sqrt (s i*s (i+1)-z^2) + Real.sqrt (s (i+1)*s (i+2)-z^2)


/-- Effective curvature after including drift in a test weight. -/
@[expose] public def charge (w h : ℕ → ℝ) (i : ℕ) :=
  (w i - 2*w (i+1) + w (i+2))/2 + w (i+1)*h i


open Bridge
theorem necessary (N : ℕ) (c : ℕ → ℝ) (z : ℝ) (hz : 0 < z)
    (o : Orbit N c z) : Feasible N c z := by
  obtain ⟨r,h0,h1,small,recF⟩ := o
  have inv : ∀ i ≤ N, dot (r i) (r (i+1)) = -z := by
    intro i
    induction i with
    | zero => intro _; simp [h0,dot,h1]
    | succ i ih =>
      intro hi
      have hh := (advance (r i) (r (i+1)) (c i / (1-norm (r (i+1))))).1
      rw [ih (Nat.le_of_lt hi)] at hh
      rw [show r (i+1+1) = step (r i) (r (i+1)) (c i / (1-norm (r (i+1)))) from recF i hi]
      exact hh
  refine ⟨fun i => norm (r i), by simp [h0,norm], ?_, ?_⟩
  · intro i hi
    have g := gram (r i) (r (i+1))
    rw [inv i hi,neg_sq] at g
    have pos : 0 < norm (r i) * norm (r (i+1)) := by
      rw [←g]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) (sq_nonneg _)
    have nn (j : ℕ) : 0 ≤ norm (r j) := by unfold norm; positivity
    exact ⟨pos_of_mul_pos_right pos (nn i),small i hi,by linarith only [g,sq_nonneg (area (r i) (r (i+1)))]⟩
  · intro i hi
    have h := weak_chain (r i) (r (i+1)) (r (i+2)) z (c i / (1-norm (r (i+1))))
      (inv i hi.le) (inv (i+1) hi) (recF i hi)
    rw [div_mul_eq_mul_div] at h
    exact h

abbrev UnitBox := ℕ → Set.Icc (0:ℝ) 1
def rad (z : ℝ) (s : UnitBox) (i : ℕ) :=
  Real.sqrt ((s i).val * (s (i+1)).val - z^2)
def both (z : ℝ) (s : UnitBox) (i : ℕ) := rad z s i + rad z s (i+1)

theorem completeChain (N : ℕ) (c : ℕ → ℝ) (z : ℝ) (hc : ∀ i < N, 0 < c i)
    (h : Feasible N c z) :
    ∃ s : ℕ → ℝ, s 0 = 1 ∧
    (∀ i ≤ N, 0 < s (i+1) ∧ s (i+1) < 1 ∧ z^2 ≤ s i*s (i+1)) ∧
    ∀ i < N, c i * s (i+1) / (1-s (i+1)) =
      Real.sqrt (s i*s (i+1)-z^2) + Real.sqrt (s (i+1)*s (i+2)-z^2) := by
  obtain ⟨s,h0,hs,hle⟩ := h
  have bound : ∀ j ≤ N+1, 0 ≤ s j ∧ s j ≤ 1 := by
    rintro (_|j) hj
    · simp [h0]
    · exact ⟨(hs j (Nat.le_of_succ_le_succ hj)).1.le,(hs j (Nat.le_of_succ_le_succ hj)).2.1.le⟩
  let a : UnitBox := fun j => if hj : j ≤ N+1 then ⟨s j, bound j hj⟩ else ⟨0, by simp⟩
  have aval (j : ℕ) (hj : j ≤ N+1) : (a j).val = s j := by simp [a,hj]
  have nn (x : UnitBox) (i : ℕ) : 0 ≤ both z x i :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let T : UnitBox →o UnitBox := {
    toFun := fun x j => match j with
      | 0 => a 0
      | i+1 => if hi : i < N then Chain.pack (both z x i) (c i) (nn x i) (hc i hi) else a (i+1)
    monotone' := by
      intro x y le j
      cases j with
      | zero => exact le_rfl
      | succ i =>
        dsimp
        split
        · apply Chain.pack_mono
          exact add_le_add (Chain.edge_mono z (le i) (le (i+1))) (Chain.edge_mono z (le (i+1)) (le (i+2)))
        · exact le_rfl }
  have inside (x : UnitBox) (i : ℕ) (hi : i < N) :
      (T x (i+1)).val = both z x i / (both z x i+c i) := by simp [T,hi,Chain.pack]
  have post : a ≤ T a := by
    rintro (_|i)
    · exact le_rfl
    by_cases hi : i < N
    · change (a (i+1)).val ≤ (T a (i+1)).val
      rw [inside a i hi]
      apply (le_div_iff₀ (add_pos_of_nonneg_of_pos (nn a i) (hc i hi))).2
      have ub := (div_le_iff₀ (sub_pos.mpr (hs i hi.le).2.1)).mp (hle i hi)
      unfold both rad
      rw [aval i (by omega),aval (i+1) (by omega),aval (i+2) (by omega)]
      nlinarith only [ub]
    · apply le_of_eq; symm; exact dite_eq_right hi
  let x := T.gfp
  have inc : a ≤ x := T.le_gfp post
  have fx : T x = x := T.map_gfp
  have endpt : x (N+1) = a (N+1) := by
    calc
      _ = T x (N+1) := congrFun fx.symm _
      _ = _ := dite_eq_right (lt_irrefl N)
  have valIn (i : ℕ) (hi : i < N) : (x (i+1)).val = both z x i / (both z x i+c i) :=
    (congrArg Subtype.val (congrFun fx.symm (i+1))).trans (inside x i hi)
  have less (i : ℕ) (hi : i ≤ N) : (x (i+1)).val < 1 := by
    rcases hi.eq_or_lt with rfl|lt
    · rw [endpt,aval _ le_rfl]; exact (hs _ le_rfl).2.1
    rw [valIn i lt]
    exact (div_lt_one (add_pos_of_nonneg_of_pos (nn x i) (hc i lt))).2 (lt_add_of_pos_right _ (hc i lt))
  have ge (i : ℕ) (hi : i ≤ N+1) : s i ≤ (x i).val := by rw [←aval i hi]; exact inc i
  refine ⟨fun j => (x j).val, ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val (congrFun fx.symm 0)).trans ((aval 0 (by omega)).trans h0)
  · intro i hi
    exact ⟨(hs i hi).1.trans_le (ge _ (by omega)),less i hi,
      (hs i hi).2.2.trans (mul_le_mul (ge _ (by omega)) (ge _ (by omega)) (hs i hi).1.le (x i).property.1)⟩
  · intro i hi
    apply (div_eq_iff (sub_pos.mpr (less i hi.le)).ne').2
    have hx := (eq_div_iff (add_pos_of_nonneg_of_pos (nn x i) (hc i hi)).ne').mp (valIn i hi)
    change c i * (x (i+1)).val = both z x i * (1-(x (i+1)).val)
    nlinarith only [hx]

def generate (x t : ℕ → ℝ) (z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | 1 => (-z,-x 1)
  | i+2 => step (generate x t z i) (generate x t z (i+1)) (t (i+1))

theorem sufficient (N : ℕ) (c : ℕ → ℝ) (z : ℝ)
    (hc : ∀ i < N, 0 < c i) (h : Feasible N c z) : Orbit N c z := by
  obtain ⟨s,h0,hs,eq⟩ := completeChain N c z hc h
  let x := fun i : ℕ => Real.sqrt (s (i-1)*s i - z^2)
  let t := fun i : ℕ => c (i-1) / (1-s i)
  let r := generate x t z
  have sq (i : ℕ) (hi : i ≤ N) : z^2 + x (i+1)^2 = s i*s (i+1) := by
    simp only [x,Nat.add_sub_cancel,Real.sq_sqrt (sub_nonneg.mpr (hs i hi).2.2)]
    ring
  have recF (i : ℕ) (_hi : i < N) : r (i+2) = step (r i) (r (i+1)) (t (i+1)) := by
    simp only [r,generate]
  have init : dot (r 0) (r 1) = -z ∧ area (r 0) (r 1) = x 1 ∧ norm (r 1) = s 1 := by
    have hh := sq 0 (Nat.zero_le _)
    rw [h0,one_mul] at hh
    simp only [r,generate,dot,area,norm,neg_sq,zero_mul,one_mul,sub_neg_eq_add,zero_add,add_zero,hh,and_self]
  have edgeEq (i : ℕ) (hi : i < N) : x (i+1) + x (i+2) = t (i+1)*s (i+1) := by
    simp only [x,t,Nat.add_sub_cancel,div_mul_eq_mul_div]
    exact (eq i hi).symm
  have inv := reconstruct N r x s t z init recF (fun i hi => (hs i hi.le).1)
    edgeEq (fun i hi => sq (i+1) hi)
  refine ⟨r, by simp [r,generate], by simp [r,generate], ?_, ?_⟩
  · intro i hi
    change norm (r (i+1)) < 1
    rw [(inv i hi).2.2]; exact (hs i hi).2.1
  · intro i hi
    change r (i+2) = step (r i) (r (i+1)) (c i / (1-norm (r (i+1))))
    rw [(inv i hi.le).2.2]
    exact recF i hi

open Finset
set_option maxHeartbeats 850000 in
theorem coercive (s m h k : ℝ)
    (hs : 0 < s) (hu : s < 1) (hm : 0 ≤ m) (hm1 : m < 1)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : k ≤ (1-h)*(1-m)) :
    k*s*(s-m)^2*(1-s)^2 ≤ (m^3-(1-h)*s^2)*(1-s)^2 + (1-h)*(1-m)^3*s^2 := by
  have a : (1-m)*s*(1-s)^2 ≤ m*(1-s^2)+(1-m)*s*(2-s) := by
    have H := mul_le_mul_of_nonneg_left (show (1-s)^2 ≤ 2-s by nlinarith)
      (show 0 ≤ (1-m)*s by exact mul_nonneg (by linarith) hs.le)
    exact H.trans (le_add_of_nonneg_left (mul_nonneg hm (by nlinarith)))
  have b := mul_le_mul_of_nonneg_left a
    (mul_nonneg (sub_nonneg.mpr hh1) (sq_nonneg (s-m)))
  have d := mul_le_mul_of_nonneg_right hk (show 0 ≤ s*(s-m)^2*(1-s)^2 by positivity)
  have f : 0 ≤ h*m^3*(1-s)^2 := by positivity
  linarith only [b,d,f]

set_option maxHeartbeats 950000 in
theorem site (u s v z c m h k : ℝ)
    (hs : 0 < s) (hu : s < 1) (hm : 0 ≤ m) (hm1 : m < 1)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : k ≤ (1-h)*(1-m))
    (coef : 4*(1-h)*(1-m)^3 ≤ c^2)
    (a : z^2 ≤ u*s) (b : z^2 ≤ s*v)
    (eq : c*s/(1-s) = Real.sqrt (u*s-z^2) + Real.sqrt (s*v-z^2)) :
    (z^2-m^3)/s + k*(s-m)^2 ≤ (u-2*s+v)/2 + h*s := by
  have sq : (c*s/(1-s))^2 ≤ 2*((u*s-z^2)+(s*v-z^2)) := by
    rw [eq]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr a), Real.sq_sqrt (sub_nonneg.mpr b),
      sq_nonneg (Real.sqrt (u*s-z^2)-Real.sqrt (s*v-z^2))]
  rw [div_pow, mul_pow, div_le_iff₀ (pow_pos (sub_pos.mpr hu) _)] at sq
  have cr := coercive s m h k hs hu hm hm1 hh hh1 hk
  rw [← le_sub_iff_add_le,div_le_iff₀ hs]
  apply le_of_mul_le_mul_right _ (show 0 < (1-s)^2 by exact pow_pos (sub_pos.mpr hu) _)
  linarith only [sq, cr, mul_le_mul_of_nonneg_right coef (sq_nonneg s)]

-- A telescoping Wronskian. No boundary conditions are hidden.
theorem transfer (w y : ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ range L, (w (i+1)*(y i-2*y (i+1)+y (i+2)) -
       (w i - 2*w (i+1) + w (i+2))*y (i+1))) =
    w L*y (L+1) - w (L+1)*y L - (w 0*y 1 - w 1*y 0) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem oneCost (s w d m z A k r : ℝ) (hs : 0 < s) (hw : 0 < w)
    (hk : 0 < k) (hr : 0 ≤ r) (ha : 0 ≤ A) (scale : 2*A ≤ k*r^2)
    (bad : (m+r)*A < z^2-m^3) (hm : 0 ≤ m) :
    w*A + d*(s-m) < w*((z^2-m^3)/s + k*(s-m)^2) + d^2/(2*k*w) := by
  have aux : d*(s-m) ≤ w*k*(s-m)^2/2 + d^2/(2*k*w) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*k*w)]
    nlinarith only [sq_nonneg (d-k*w*(s-m))]
  have P : A < (z^2-m^3)/s + k*(s-m)^2/2 := by
    by_cases small : s ≤ m+r
    · have h : A < (z^2-m^3)/s :=
        (lt_div_iff₀ hs).2 (by nlinarith only [bad,mul_le_mul_of_nonneg_right small ha])
      exact lt_add_of_lt_of_nonneg h (by positivity)
    · have b1 := mul_lt_mul_of_pos_left (show r^2 < (s-m)^2 by nlinarith) hk
      have b2 : 0 < (z^2-m^3)/s := div_pos (lt_of_le_of_lt (by positivity) bad) hs
      linarith
  linarith only [aux,mul_lt_mul_of_pos_left P hw]


/-- Eliminate all phase and sign choices in a finite nonautonomous
reflection recurrence. The index zero of c refers to the first interior site. -/
public theorem orbit_iff (N : ℕ) (c : ℕ → ℝ) (z : ℝ)
    (hc : ∀ i < N, 0 < c i) (hz : 0 < z) :
    Orbit N c z ↔ Feasible N c z := by
  exact ⟨necessary N c z hz, sufficient N c z hc⟩

/-- Decreasing the rotation parameter or the positive coefficients preserves
existence, even though the signed recurrence is not a monotone map. -/
public theorem comparison (N : ℕ) (c d : ℕ → ℝ) (y z : ℝ)
    (hd : ∀ i < N, 0 < d i) (hdc : ∀ i < N, d i ≤ c i)
    (hy : 0 < y) (hyz : y ≤ z) (h : Orbit N c z) : Orbit N d y := by
  obtain ⟨s,h0,hs,hc⟩ := necessary N c z (hy.trans_le hyz) h
  have le : y^2 ≤ z^2 := by nlinarith
  apply sufficient N d y hd
  refine ⟨s,h0,fun i hi => ⟨(hs i hi).1,(hs i hi).2.1,le.trans (hs i hi).2.2⟩,?_⟩
  intro i hi
  apply le_trans _ ((hc i hi).trans _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc i hi) (hs i hi.le).1.le)
      (sub_nonneg.mpr (hs i hi.le).2.1.le)
  · exact add_le_add (Real.sqrt_le_sqrt (sub_le_sub_left le _)) (Real.sqrt_le_sqrt (sub_le_sub_left le _))


/-- A computable upper bound for any contiguous positive-length block.
The weights, drift and scalar bounds can all be chosen before knowing the orbit. -/
public theorem block_bound (N p L : ℕ) (c w h : ℕ → ℝ) (z m k A r : ℝ)
    (len : 0 < L) (fits : p + L ≤ N)
    (hc : ∀ i < N, 0 < c i) (hz : 0 < z)
    (hm : 0 ≤ m) (hm1 : m < 1) (hk : 0 < k)
    (hr : 0 ≤ r) (ha : 0 ≤ A) (scale : 2*A ≤ k*r^2)
    (left : w 0 = 0) (right : w (L+1) = 0)
    (hw : ∀ i < L, 0 < w (i+1))
    (data : ∀ i < L, 0 ≤ h i ∧ h i ≤ 1 ∧ k ≤ (1-h i)*(1-m) ∧
        4*(1-h i)*(1-m)^3 ≤ (c (p+i))^2)
    (budget : (w 1 + w L)/2 + (∑ i ∈ Finset.range L,
        ((charge w h i)^2/(2*k*w (i+1)) + w (i+1)*h i*m)) ≤
        ∑ i ∈ Finset.range L, w (i+1)*A)
    (orb : Orbit N c z) : z^2 - m^3 ≤ (m+r)*A := by
  obtain ⟨s,h0,hs,eq⟩ := completeChain N c z hc (necessary N c z hz orb)
  by_contra! bad
  let y := fun j => s (p+j) - m
  have point (i : ℕ) (hi : i ∈ Finset.range L) :
      w (i+1)*A < (w (i+1)*(y i-2*y (i+1)+y (i+2)) -
       (w i - 2*w (i+1) + w (i+2))*y (i+1))*(1/2) +
       ((charge w h i)^2/(2*k*w (i+1)) + w (i+1)*h i*m) := by
    have il := Finset.mem_range.mp hi
    have u : p+i < N := by omega
    obtain ⟨a,b,d,f⟩ := data i il
    obtain ⟨pos,lt,r1⟩ := hs (p+i) u.le
    have L1 := site _ _ _ _ _ _ _ _ pos lt hm hm1 a b d f r1 (hs (p+i+1) u).2.2 (eq _ u)
    have L2 := oneCost _ _ (charge w h i) _ _ _ _ _ pos (hw i il) hk hr ha scale bad hm
    have L3 := mul_le_mul_of_nonneg_left L1 (hw i il).le
    simp only [y,← Nat.add_assoc,charge] at L2 ⊢
    linarith only [L2,L3]
  have sum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr len.ne') point
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,transfer,left,right] at sum
  have ub (j : ℕ) (hj : p+j ≤ N+1) : y j ≤ 1 := by
    unfold y
    cases e : p+j with
    | zero => rw [h0]; linarith
    | succ i =>
      have hi : i ≤ N := by omega
      exact sub_le_self _ hm |>.trans (hs i hi).2.1.le
  have hL : 0 < w L := by
    simpa [Nat.sub_add_cancel len] using hw (L-1) (by omega)
  have l := mul_le_mul_of_nonneg_left (ub 0 (by omega)) (hw 0 len).le
  have t := mul_le_mul_of_nonneg_left (ub (L+1) (by omega)) hL.le
  rw [← Finset.sum_mul] at budget
  linarith only [l,t,budget,sum]


end
end Cubic
