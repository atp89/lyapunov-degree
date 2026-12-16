module

public import TailOperator
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

open Real Collision
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
abbrev E := lp (fun _ : ℕ => ℂ) 1
namespace Tail
def w (r : ℝ) (i : ℕ) := 1+r*(i+1)
def read (r : ℝ) (x : E) (i : ℕ) := x i / (w r i:ℂ)
def data (r : ℝ) (a : ℕ → ℂ) := ∑' i, w r i*‖a i‖
def Good (r : ℝ) (a : ℕ → ℂ) := Summable (fun i => w r i*‖a i‖)
variable {r s : ℝ} {a : ℕ → ℂ}
theorem wn (hr : 0 < r) (i : ℕ) : 1 ≤ w r i := le_add_of_nonneg_right (by positivity)
theorem wp (hr : 0 < r) (i : ℕ) : 0 < w r i := zero_lt_one.trans_le (wn hr i)
theorem mono (hr : 0 < r) : Monotone (w r) := by
  intro i j ij
  unfold w;gcongr
theorem summable (x : E) : Summable (fun i => ‖x i‖) := by
  simpa using x.2.summable (by simp)
theorem normal (x : E) : ∑' i, ‖x i‖ = ‖x‖ := by
  simpa using (lp.norm_rpow_eq_tsum (by simp) x).symm
theorem read_norm (hr : 0 < r) (x : E) (i : ℕ) : w r i*‖read r x i‖ = ‖x i‖ := by
  rw [read,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wp hr i)]
  field_simp [(wp hr i).ne']
theorem read_sums (hr : 0 < r) (x : E) :
    Summable (fun i => ‖read r x i‖) ∧ (∑' i, ‖read r x i‖) ≤ ‖x‖ := by
  have cmp (i) : ‖read r x i‖ ≤ ‖x i‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) (wn hr i)).trans_eq (read_norm hr x i)
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) cmp (summable x)
  exact ⟨s,(s.tsum_le_tsum cmp (summable x)).trans_eq (normal x)⟩
def pack (hr : 0 < r) (h : Good r a) : E :=
  ⟨fun i => (w r i:ℂ)*a i,by
    apply memℓp_gen
    simpa [Good,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wp hr _)] using h⟩
theorem unpack (hr : 0 < r) (h : Good r a) : read r (pack hr h) = a := by
  ext i
  change (w r i:ℂ)*a i/(w r i:ℂ) = a i
  have nz : (w r i:ℂ) ≠ 0 := by exact_mod_cast (wp hr i).ne'
  field_simp
theorem cost (hr : 0 < r) (h : Good r a) : ‖pack hr h‖ = data r a := by
  rw [←normal,data]
  apply tsum_congr;intro i
  change ‖(w r i:ℂ)*a i‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (wp hr i)]
def op (hr : 0 < r) (hs : 0 < s) (h : Good r a) (x : E) : E :=
  pack hr (show Good r (down a (read s x)) from
    (down_bound _ (mono hr) (wn hr) a _ h (read_sums hs x).1).2.1)
theorem op_norm (hr : 0 < r) (hs : 0 < s) (h : Good r a) (x : E) :
    ‖op hr hs h x‖ ≤ data r a * ‖x‖ := by
  rw [op,cost]
  have v := (down_bound _ (mono hr) (wn hr) a _ h (read_sums hs x).1).2.2
  exact v.trans (mul_le_mul_of_nonneg_left (read_sums hs x).2
    (tsum_nonneg fun i => mul_nonneg (wp hr i).le (norm_nonneg _)))
theorem op_sub (hr : 0 < r) (hs : 0 < s) (h : Good r a) (x y : E) :
    op hr hs h (x-y) = op hr hs h x - op hr hs h y := by
  have g (v : E) (i) :=
    ((down_bound _ (mono hr) (wn hr) a _ h (read_sums hs v).1).1 i).of_norm
  have eq (i) : down a (read s (x-y)) i = down a (read s x) i - down a (read s y) i := by
    unfold down
    rw [←(g x i).tsum_sub (g y i)]
    apply tsum_congr;intro j
    simp [read,sub_div,mul_sub]
  apply lp.ext;funext i
  change (w r i:ℂ)*down a (read s (x-y)) i =
    (w r i:ℂ)*down a (read s x) i - (w r i:ℂ)*down a (read s y) i
  rw [eq,mul_sub]
end Tail
end DegreeLaw
