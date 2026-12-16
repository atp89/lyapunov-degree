module

public import TailBound

@[expose] public section

open Finset Real Balanced Collision
noncomputable section
namespace Ordered
def floorK (m : ℕ) (a q l : ℝ) :=
  min (a/(2*(9*J)^m)) (l*(q^m/32)/4^m)
theorem floorK_pos {m : ℕ} {a q l : ℝ} (pa : 0 < a) (pq : 0 < q) (pl : 0 < l) :
    0 < floorK m a q l := by
  have := jp
  unfold floorK
  positivity
namespace Frame
variable {m : ℕ} (f : Frame m) {q g l a A : ℝ}
def realU (A q l : ℝ) := A*f.B + l*(f.t*f.corr q)
theorem real_positive (c : f.Cut q g) (pa : 0 < a) (ha : a ≤ A) (pl : 0 < l)
    (budget : l*(m*(C*4^m)) ≤ a/(2*(9*J)^m)) :
    floorK m a q l * f.S ≤ f.realU A q l := by
  have ps := f.spos
  have pj := jp
  have p := pa.trans_le ha
  have pq := c.pq
  unfold floorK realU
  by_cases core : ∃ i, f.core i
  · obtain ⟨i,hi⟩ := core
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) ps.le).trans
    apply le_add_of_nonneg_of_le (mul_nonneg p.le f.bnn)
    apply le_of_mul_le_mul_left _ (f.hp i)
    calc
      _ = (l*(q^m/32)/4^m)*(f.h i*f.S) := by ring
      _ ≤ (l*(q^m/32)/4^m)*(4^m*f.t) :=
        mul_le_mul_of_nonneg_left (f.hbound i hi) (by positivity)
      _ = l*f.t*(q^m/32) := by field_simp
      _ ≤ l*f.t*(f.h i*f.corr q) :=
        mul_le_mul_of_nonneg_left (f.inside c i hi) (mul_pos pl f.pt).le
      _ = _ := by ring
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) ps.le).trans
    have low : 2*(a/(2*(9*J)^m)*f.S) ≤ A*f.B := by
      have u := mul_le_mul_of_nonneg_left (f.outside (not_exists.mp core))
        (show 0 ≤ a/(2*(9*J)^m) by positivity)
      have e : 2*(a/(2*(9*J)^m)*((9*J)^m*f.B)) = a*f.B := by field_simp
      linarith only [e,u,mul_le_mul_of_nonneg_right ha f.bnn]
    have neg := mul_le_mul_of_nonneg_left (neg_le_abs (f.corr q)) (mul_pos pl f.pt).le
    linarith only [neg,low,mul_le_mul_of_nonneg_left (f.perturb c) pl.le,
      mul_le_mul_of_nonneg_right budget ps.le]
end Frame
theorem choices (m : ℕ) {a g : ℝ} (pa : 0 < a) (pg : 0 < g) :
    ∃ q l H : ℝ, 0 < q ∧ q ≤ 1 ∧ (m:ℝ)*(q*(2*C)) ≤ 1/32 ∧
    0 < l ∧ l*(m*(C*4^m)) ≤ a/(2*(9*J)^m) ∧
    0 < H ∧ H ≤ q^m*q*g ∧ H ≤ 1/2 ∧ 0 < floorK m a q l := by
  have pc := cp
  have pj := jp
  let q := 1/(1+64*m*C)
  let l := a/(2*(9*J)^m)/(1+m*(C*4^m))
  have pq : 0 < q := by unfold q;positivity
  have pl : 0 < l := by unfold l;positivity
  refine ⟨q,l,min (q^m*q*g) (1/2),pq,?_,?_,pl,?_,by positivity,min_le_left _ _,
    min_le_right _ _,floorK_pos pa pq pl⟩
  · unfold q
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  · have eq : q*(1+64*m*C)=1 := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,pq]
  · have eq : l*(1+m*(C*4^m))=a/(2*(9*J)^m) := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,pl]
end Ordered
