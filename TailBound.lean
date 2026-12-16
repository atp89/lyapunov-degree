module

public import Compare

@[expose] public section

open Finset Real Balanced Collision
noncomputable section
namespace Ordered.Frame
variable {m : ℕ} (f : Frame m) {q g : ℝ}
def term (q : ℝ) (i : Fin m) := q^i.val * K (f.r i) (f.y i)
def corr (q : ℝ) := ∑ i, f.term q i
structure Cut (q g : ℝ) : Prop where
  pq : 0 < q
  oq : q ≤ 1
  budget : (m:ℝ)*(q*(2*C)) ≤ 1/32
  pg : 0 < g
  small : ∀ i, f.h i ≤ q^m*q*g
  half : ∀ i, f.h i ≤ 1/2
  self : ∀ i, f.core i → |f.y i-f.h i| ≤ f.s i
  earlier : ∀ i j, f.core i → j < i →
    g ≤ f.s j ∨ |f.y j-(f.a j i+f.h j)| ≤ f.s i
theorem scale_abs (i : Fin m) (q : ℝ) (pq : 0 < q) :
    |f.term q i| = q^i.val * |K (f.r i) (f.y i)| := by
  rw [term,abs_mul,abs_of_pos (pow_pos pq _)]
theorem perturb (c : f.Cut q g) :
    f.t*|f.corr q| ≤ m*(C*4^m)*f.S := by
  have cmp : ∀ i, f.t*|f.term q i| ≤ (C*4^m)*f.S := by
    intro i
    rw [f.scale_abs i q c.pq]
    have w := pow_le_one₀ c.pq.le c.oq (n:=i.val)
    calc
      _ ≤ f.t * |K (f.r i) (f.y i)| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) w) f.pt.le
      _ ≤ (f.d i * (4^m*f.S)) * |K (f.r i) (f.y i)| :=
        mul_le_mul_of_nonneg_right (f.tbound i) (abs_nonneg _)
      _ = (f.d i * |K (f.r i) (f.y i)|)*(4^m*f.S) := by ring
      _ ≤ C*(4^m*f.S) := mul_le_mul_of_nonneg_right (f.kabs i) (by have := f.spos;positivity)
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun i => f.term q i) univ) f.pt.le
  rw [mul_sum] at h
  have v := h.trans (sum_le_sum (fun i _ => cmp i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at v
  exact v
theorem other (c : f.Cut q g) (i j : Fin m) (hi : f.core i) (ne : j ≠ i) :
    -(q^i.val*(q*(2*C))) ≤ f.h i * f.term q j := by
  have pq := c.pq
  have pc := cp
  have p := f.hp i
  have reduce : f.h i * q^j.val ≤ q^i.val*q*(2*f.d j) →
      -(q^i.val*(q*(2*C))) ≤ f.h i * f.term q j := by
    intro l
    have e := mul_le_mul_of_nonneg_right l (abs_nonneg (K (f.r j) (f.y j)))
    have u := mul_le_mul_of_nonneg_left (f.kabs j) (show 0 ≤ q^i.val*q*2 by positivity)
    have v := mul_le_mul_of_nonneg_left (neg_le_abs (K (f.r j) (f.y j)))
      (show 0 ≤ f.h i*q^j.val by positivity)
    unfold term
    linarith only [e,u,v]
  rcases lt_or_gt_of_ne ne with earlier|later
  · rcases c.earlier i j hi earlier with far|near
    · apply reduce
      have l := pow_le_pow_of_le_one pq.le c.oq (show i.val ≤ m by omega)
      have s : g ≤ 2*f.d j := by unfold d;linarith [f.rp j,c.pg]
      exact (mul_le_of_le_one_right p.le (pow_le_one₀ pq.le c.oq)).trans
        ((c.small i).trans (mul_le_mul (mul_le_mul_of_nonneg_right l pq.le) s c.pg.le (by positivity)))
    · have l : 0 ≤ f.y j := by linarith [(abs_le.mp near).1,f.lip j i,hi.2]
      have s := Real.sin_nonneg_of_nonneg_of_le_pi l ((le_abs_self _).trans (f.yp j))
      have d := (chord_bounds (f.rp j) (f.yp j)).1
      unfold term K
      exact le_trans (by exact neg_nonpos.mpr (by positivity)) (by positivity)
  · apply reduce
    have w := pow_le_pow_of_le_one pq.le c.oq (show i.val+1 ≤ j.val by omega)
    rw [pow_succ] at w
    rw [mul_comm (f.h i)]
    exact mul_le_mul w (f.low_d i j hi) p.le (by positivity)
theorem inside (c : f.Cut q g) (i : Fin m) (hi : f.core i) :
    q^m/32 ≤ f.h i * f.corr q := by
  have pq := c.pq
  have pc := cp
  have s : q^i.val/16 ≤ f.h i * f.term q i := by
    have e := own (f.hp i) (c.half i) ((c.self i hi).trans hi.2) (f.yp i)
    rw [term,r,max_eq_left hi.1]
    linarith only [mul_le_mul_of_nonneg_left e (pow_pos pq i.val).le]
  have each : ∀ j, (if j=i then q^i.val/16 else 0) - q^i.val*(q*(2*C))
      ≤ f.h i * f.term q j := by
    intro j
    split
    · subst j;exact le_trans (sub_le_self _ (by positivity)) s
    · rw [zero_sub];exact f.other c i j hi (by assumption)
  have e := sum_le_sum (s:=univ) (fun j _ => each j)
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,←mul_sum] at e
  unfold corr
  linarith only [e,mul_le_mul_of_nonneg_left c.budget (pow_pos pq i.val).le,
    pow_le_pow_of_le_one pq.le c.oq (show i.val ≤ m by omega)]
end Ordered.Frame
