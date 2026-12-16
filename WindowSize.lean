module

public import FactorDisk

@[expose] public section

open Finset Real OneWindow Collision
open Balanced (L Geometry)
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m)) {K : ℝ}
def win (K : ℝ) (z : ℂ) := rational (center g) g.r (K/g.n) (tone z)
def upperC (m : ℕ) := L * L^m * 4^m
def lowerC (m : ℕ) := (2:ℝ)*2^m
theorem winSize (hr : ∀ i,g.r i ≤ 1) (pk : 0 < K) (s : ℝ) :
    weight g K s ≤ lowerC m*‖win g K s‖ ∧ ‖win g K s‖ ≤ upperC m*weight g K s := by
  let S := ∏ i,g.d s i^2
  let P := ∏ i,radius2 g s i
  let E := ∑ i,g.r i / radius2 g s i
  have pn := g.pn
  have pd := posD g s
  have pl : 0 < L := by unfold L;positivity
  have hd (i) := (g.circ i).pos.trans_le ((g.circ i).le s)
  have ps : 0 < S := prod_pos (fun i _ => sq_pos_of_pos (hd i))
  have px (i) : 0 < radius2 g s i := sq_pos_of_pos
    (denom_pos (center g) g.r (fun j => (g.circ j).pos) i _ (circle_unit s).le)
  have pp : 0 < P := prod_pos (fun i _ => px i)
  have he : 0 ≤ E := sum_nonneg (fun i _ => div_nonneg (g.circ i).pos.le (px i).le)
  have ph := posH g s
  have cmp (i) := radial g s i (hr i)
  have su : S ≤ L^m*P := by
    have q := prod_le_prod₀ (s:=univ) (fun i _ => sq_nonneg _) (fun i _ => (cmp i).1)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at q;exact q
  have pu : P ≤ 2^m*S := by
    have q := prod_le_prod₀ (s:=univ) (fun i _ => (px i).le) (fun i _ => (cmp i).2)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at q;exact q
  have hu : OneWindow.H g s ≤ 2*E := by
    unfold E OneWindow.H Balanced.density;rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos (hd i)) (px i)]
    linarith only [mul_le_mul_of_nonneg_left (cmp i).2 (g.circ i).pos.le]
  have eu : E ≤ L*OneWindow.H g s := by
    unfold E OneWindow.H Balanced.density;rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [←mul_div_assoc,div_le_div_iff₀ (px i) (sq_pos_of_pos (hd i))]
    linarith only [mul_le_mul_of_nonneg_left (cmp i).1 (g.circ i).pos.le]
  have val : ‖win g K s‖ = K/g.n * (E/P) := by
    rw [←mul_div_assoc]
    exact magnitude (center g) g.r (fun j => (g.circ j).pos) (div_pos pk pn).le _ (circle_unit s)
  have we : weight g K s = K/g.n * (OneWindow.H g s / (4^m*S)) := by
    unfold weight Balanced.Geometry.Y
    rw [Fintype.card_fin]
    change K*g.D s*OneWindow.H g s/(g.n*g.D s*(4^m*S)) = _
    field_simp
  rw [val,we,mul_left_comm (lowerC m),mul_left_comm (upperC m)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (div_pos pk pn).le
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) pp]
    have v := mul_le_mul hu pu pp.le (by positivity)
    have u := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n:=m))
      (show 0 ≤ (2*E)*(2^m*S) by positivity)
    unfold lowerC;linarith only [v,u]
  · apply mul_le_mul_of_nonneg_left _ (div_pos pk pn).le
    rw [←mul_div_assoc,div_le_div_iff₀ pp (by positivity)]
    have v := mul_le_mul eu su ps.le (by positivity)
    unfold upperC
    linarith only [mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ 4^m by positivity)]
end Soft
