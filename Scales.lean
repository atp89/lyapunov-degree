module

public import Chord
public import Radii

@[expose] public section

open Finset Real Balanced Collision
noncomputable section
namespace Ordered
def base (b s : ℝ) := b^2 + 2*(1-b)*(1-cos s)
def J := 4*L + (1+2*π)^2
def C := 2*L
theorem jp : 0 < J := by unfold J L; positivity
theorem cp : 0 < C := by unfold C L; positivity
theorem base_bounds {b s : ℝ} (hb : 0 ≤ b) (bb : b ≤ 1) (hs : 0 ≤ s) (ps : s ≤ π) :
    (b+s)^2 ≤ J*base b s ∧ base b s ≤ (b+s)^2 := by
  have hc := cos_le_one s
  have ge : b^2 ≤ base b s := by unfold base; nlinarith
  have nn := (sq_nonneg b).trans ge
  constructor
  · by_cases sm : b ≤ 1/2
    · have a := cos_le_one_sub_mul_cos_sq (show |s| ≤ π by rwa [abs_of_nonneg hs])
      have e : 2/π^2*s^2 ≤ 1-cos s := by linarith
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
      have u : 1-cos s ≤ base b s := by unfold base; nlinarith
      unfold J L
      nlinarith only [sq_nonneg (b-s),ge,e,nn,mul_le_mul_of_nonneg_left u (sq_nonneg π),
        mul_nonneg (sq_nonneg π) nn,mul_nonneg (sq_nonneg (1+2*π)) nn]
    · have v : b+s ≤ (1+2*π)*b := by nlinarith [pi_pos]
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ b+s) v 2
      rw [mul_pow] at h
      unfold J
      have lp : 0 < L := by unfold L; positivity
      nlinarith only [h,mul_le_mul_of_nonneg_left ge (sq_nonneg (1+2*π)),mul_nonneg lp.le nn]
  · unfold base
    nlinarith [one_sub_sq_div_two_le_cos (x:=s)]
def K (r y : ℝ) := sin y / chord r y
theorem kernel_abs {r s h y : ℝ} (pr : 0 < r) (hr : h ≤ r)
    (hy : |y| ≤ π) (tri : s ≤ |y|+h) (_hs : 0 ≤ s) :
    (r+s)*|K r y| ≤ C := by
  obtain ⟨p,_,u⟩ := chord_bounds pr hy
  unfold C K
  rw [abs_div,abs_of_pos p,← mul_div_assoc,div_le_iff₀ p]
  nlinarith only [u, mul_le_mul (show r+s ≤ 2*(r+|y|) by linarith [abs_nonneg y])
    (abs_sin_le_abs (x:=y)) (abs_nonneg _) (by positivity : 0 ≤ 2*(r+|y|)),
    mul_nonneg pr.le (abs_nonneg y)]
theorem own {h y : ℝ} (ph : 0 < h) (hh : h ≤ 1/2) (hy : |y-h| ≤ h/2)
    (py : |y| ≤ π) : 1/16 ≤ h*K h y := by
  obtain ⟨a,b⟩ := abs_le.mp hy
  have y0 : 0 < y := by linarith
  have y1 : y ≤ 1 := by linarith
  have ys : y/2 ≤ sin y := by
    nlinarith [sin_gt_sub_cube y0,pow_le_pow_left₀ y0.le y1 2,
      mul_le_mul_of_nonneg_left (show y^2 ≤ 1 by nlinarith) y0.le]
  have up : chord h y ≤ 4*h^2 := by
    unfold chord
    nlinarith [one_sub_sq_div_two_le_cos (x:=y)]
  unfold K
  rw [← mul_div_assoc,le_div_iff₀ (chord_bounds ph py).1]
  nlinarith
variable {m : ℕ}
structure Frame (m : ℕ) where
  b : Fin m → ℝ
  h : Fin m → ℝ
  s : Fin m → ℝ
  y : Fin m → ℝ
  a : Fin m → Fin m → ℝ
  t : ℝ
  pt : 0 < t
  bn : ∀ i, 0 ≤ b i
  bo : ∀ i, b i ≤ 1
  hp : ∀ i, 0 < h i
  sn : ∀ i, 0 ≤ s i
  sp : ∀ i, s i ≤ π
  yp : ∀ i, |y i| ≤ π
  an : ∀ i j, 0 ≤ a i j
  tr : ∀ i j k, a i k ≤ a i j + a j k
  ts : ∀ i j, s j ≤ s i + a i j
  ta : ∀ i j, a i j ≤ s i + s j
  ty : ∀ i, s i ≤ |y i| + h i
  eq : ∀ i, mass (h i) (fun j => a i j+b j) = t
namespace Frame
variable (f : Frame m)
def r (i : Fin m) := max (f.h i) (f.b i)
def d (i : Fin m) := f.r i + f.s i
def S := ∏ i, f.d i ^ 2
def B := ∏ i, base (f.b i) (f.s i)
def core (i : Fin m) := f.b i ≤ f.h i ∧ f.s i ≤ f.h i/2
theorem hr (i : Fin m) : f.h i ≤ f.r i := le_max_left _ _
theorem br (i : Fin m) : f.b i ≤ f.r i := le_max_right _ _
theorem rp (i : Fin m) : 0 < f.r i := (f.hp i).trans_le (f.hr i)
theorem dp (i : Fin m) : 0 < f.d i := add_pos_of_pos_of_nonneg (f.rp i) (f.sn i)
theorem spos : 0 < f.S := prod_pos fun i _ => pow_pos (f.dp i) _
theorem lip (i j : Fin m) : f.h j ≤ f.h i + f.a i j := by
  by_contra! h
  have cmp : (∏ k, (f.h i+(f.a i k+f.b k))^2) ≤ ∏ k, (f.h j+(f.a j k+f.b k))^2 :=
    prod_le_prod₀ (by intros; positivity) (fun k _ =>
      pow_le_pow_left₀ (by linarith [f.hp i,f.an i k,f.bn k]) (by linarith [f.tr i j k]) _)
  have p := f.hp i
  have v := (mul_le_mul_of_nonneg_left cmp p.le).trans_lt
    (mul_lt_mul_of_pos_right (show f.h i < f.h j by linarith [f.an i j])
      (prod_pos (s:=univ) (f:=fun k => (f.h j+(f.a j k+f.b k))^2)
      (fun k _ => pow_pos (by linarith [f.hp j,f.an j k,f.bn k]) _)))
  exact (ne_of_lt v) ((f.eq i).trans (f.eq j).symm)
end Frame
end Ordered
