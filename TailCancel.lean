module

public import TailMap
public import Hankel

@[expose] public section

open Collision Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw.Tail
variable {m : ℕ} {r : Fin m → ℝ} {a : Fin m → ℕ → ℂ}
  {b : Fin m → Fin m → ℕ → ℂ} {η : Fin m → ℝ} {v : ℝ → ℂ}
  {W χ : Fin m → ℝ → ℂ}
structure Split (v : ℝ → ℂ) (W χ : Fin m → ℝ → ℂ)
    (a : Fin m → ℕ → ℂ) (b : Fin m → Fin m → ℕ → ℂ) where
  B : Fin m → Fin m → ℝ → ℂ
  C : ℝ
  bd : ∀ i j t, ‖B i j t‖ ≤ C
  mul : ∀ i j t, W i t*B i j t = χ i t*v t^2*conj (W j t)
  aw : ∀ i, AnalyticTrace (W i)
  seed : ∀ i, AnalyticTrace (fun t => χ i t*v t-W i t*wave (a i) t)
  pair : ∀ i j, AnalyticTrace (fun t => B i j t-wave (b i j) t)
theorem cancel (R : Rows r η a b) (S : Split v W χ a b) (x : Fin m → E) (i : Fin m) :
    AnalyticTrace (fun t => χ i t*(v t+v t^2*conj (∑ j, W j t*eval (r j) (x j) t))+
      W i t*eval (r i) (R.next x i) t) := by
  let u := fun j t => W i t*(S.B i j t*conj (eval (r j) (x j) t)
    -wave (down (b i j) (read (r j) (x j))) t)
  have z (j) : AnalyticTrace (u j) :=
    (S.aw i).mul (residual (abs (R.pr i) (R.gb i j)) (read_sums (R.pr j) (x j)).1
      (S.pair i j) (S.bd i j))
  have an := add_trace (S.seed i) (trace_sum z)
  convert an using 1
  funext t
  rw [R.value,map_sum]
  have e : ∑ j, u j t =
       χ i t*v t^2*(∑ j, conj (W j t*eval (r j) (x j) t)) -
       W i t*(∑ j, wave (down (b i j) (read (r j) (x j))) t) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro j _
    unfold u
    rw [mul_sub,←mul_assoc,S.mul,map_mul];ring
  rw [e];ring
theorem part_bound {r : ℝ} (pr : 0 < r) (V Z : ℂ) (hv : ‖V‖ = 1) (hz : ‖Z‖ ≤ 1) (x : E) (t : ℝ) :
    |part V (Z*eval r x t)| ≤ 2*‖x‖ := by
  rw [part,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,hv,one_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (evalD pr x t).1
end DegreeLaw.Tail
