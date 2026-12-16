module

public import BridgeFlow
public import MainBound

@[expose] public section

open Balanced Real Finset OneWindow
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m))
def center (i : Fin m) : ℝ := Classical.choose (Pulse.chart (g.circ i))
theorem chart (i : Fin m) (t : ℝ) :
    g.d t i = g.r i+DegreeLaw.arc t (center g i) :=
  Classical.choose_spec (Pulse.chart (g.circ i)) t
def Q (t : ℝ) (i : Fin m) := chord (g.r i) (t-center g i)
theorem compare (t : ℝ) (i : Fin m) :
    0 < Q g t i ∧ Q g t i ≤ (g.d t i)^2 ∧ (g.d t i)^2 ≤ L * Q g t i := by
  rw [chart]
  unfold DegreeLaw.arc Q
  have v := chord_bounds (g.circ i).pos (DegreeLaw.principal (t-center g i))
  have e : chord (g.r i) (DegreeLaw.center (t-center g i)) = chord (g.r i) (t-center g i) := by
    unfold chord DegreeLaw.center;rw [cos_add_int_mul_two_pi]
  rwa [e] at v
def H (t : ℝ) := ∑ i, (Q g t i)⁻¹
def height (t : ℝ) := (√(H g t))⁻¹
theorem hit (t : ℝ) (i : Fin m) : (Q g t i)⁻¹ ≤ H g t :=
  single_le_sum (f:=fun i => (Q g t i)⁻¹) (fun j _ => (inv_pos.mpr (compare g t j).1).le) (mem_univ i)
theorem hp (t : ℝ) : 0 < H g t :=
  (inv_pos.mpr (compare g t (g.j t)).1).trans_le (hit g t _)
theorem positive (t : ℝ) : 0 < height g t := inv_pos.mpr (Real.sqrt_pos.mpr (hp g t))
def scale (m : ℕ) := √((m:ℝ)*L)
theorem sc (g : Geometry (Fin m)) : 1 ≤ scale m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from Nat.succ_le_of_lt (Nat.zero_lt_of_lt (g.j 0).isLt))
  have hL : 1 ≤ L := by unfold L;nlinarith [sq_nonneg π]
  exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm hL)
theorem size (t : ℝ) : height g t ≤ g.D t ∧ g.D t ≤ scale m * height g t := by
  have d := posD g t
  have h := hp g t
  have low : 1 ≤ H g t*g.D t^2 := by
    have q := (compare g t (g.j t)).1
    have r : Q g t (g.j t) ≤ g.D t^2 := (compare g t _).2.1
    exact (show 1 ≤ (Q g t (g.j t))⁻¹ * Q g t (g.j t) from (inv_mul_cancel₀ q.ne').symm.le).trans
      (mul_le_mul (hit g t _) r q.le h.le)
  have high : H g t*g.D t^2 ≤ (m:ℝ)*L := by
    unfold H;rw [sum_mul]
    have cmp (i : Fin m) : (Q g t i)⁻¹*g.D t^2 ≤ L := by
      rw [inv_mul_le_iff₀ (compare g t i).1,mul_comm]
      exact (pow_le_pow_left₀ d.le (g.near t i) 2).trans (compare g t i).2.2
    simpa using sum_le_sum (s:=univ) (fun i _ => cmp i)
  have sp := Real.sqrt_pos.mpr h
  unfold height scale
  rw [inv_eq_one_div,div_le_iff₀ sp,←mul_div_assoc,mul_one,le_div_iff₀ sp]
  have eq : (g.D t * √(H g t))^2 = H g t*g.D t^2 := by rw [mul_pow,Real.sq_sqrt h.le,mul_comm]
  constructor
  · exact le_of_sq_le_sq (by rw [eq,one_pow];exact low) (by positivity)
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [eq,Real.sq_sqrt (le_trans zero_le_one (low.trans high))]
    exact high
end Soft
