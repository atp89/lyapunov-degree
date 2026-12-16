module

public import TailSpace
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

open Collision Real Metric Finset
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw.Tail
variable {r s : ℝ} {a : ℕ → ℂ}
def neg (t : ℝ) (i : ℕ) := (conj (diskArg t))^(i+1)
def wave (a : ℕ → ℂ) (t : ℝ) := ∑' i, a i*neg t i
def normed (a : ℕ → ℂ) := ∑' i, ‖a i‖
theorem unit (t i) : ‖neg t i‖ = 1 := by simp [neg,norm_pow,arg_unit]
theorem abs (hr : 0 < r) (ha : Good r a) : Summable (fun i => ‖a i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => le_mul_of_one_le_left (norm_nonneg _) (wn hr i)) ha
theorem series (ha : Summable (fun i => ‖a i‖)) (t : ℝ) :
    Summable (fun i => a i*neg t i) := by
  apply Summable.of_norm;simpa only [norm_mul,unit,mul_one] using
    (show Summable (fun i => ‖a i*neg t i‖) by simp only [norm_mul,unit,mul_one];exact ha)
theorem magnitude (ha : Summable (fun i => ‖a i‖)) (t : ℝ) :
    ‖wave a t‖ ≤ normed a := by
  have v := norm_tsum_le_tsum_norm (show Summable (fun i => ‖a i*neg t i‖) by
    simp only [norm_mul,unit,mul_one];exact ha)
  simpa only [norm_mul,unit,mul_one,wave,normed] using v
theorem trace_tsum {u : ℕ → ℝ → ℂ} {b : ℕ → ℝ} (an : ∀ i, AnalyticTrace (u i))
    (h : Summable b) (le : ∀ i t, ‖u i t‖ ≤ b i) :
    AnalyticTrace (fun t => ∑' i, u i t) := by
  unfold AnalyticTrace at an
  choose f hf val using an
  have bd (i) (z : ℂ) (hz : z ∈ closure (ball (0:ℂ) 1)) : ‖f i z‖ ≤ b i := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hf i) _ hz
    intro w hw
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hw
    obtain ⟨t,rfl⟩ := arg_onto hw
    rw [val];apply le
  refine ⟨fun z => ∑' i, f i z,⟨?_,continuousOn_tsum (fun i => (hf i).2) h bd⟩,?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm h (fun i => (hf i).1)
      isOpen_ball (fun i z hh => bd i z (subset_closure hh))
  · intro t;apply tsum_congr;intro i;exact val i t
theorem const_trace (a : ℂ) : AnalyticTrace (fun _ => a) :=
  ⟨fun _ => a,(differentiable_const _).diffContOnCl,fun _ => rfl⟩
theorem add_trace {u v} (h : AnalyticTrace u) (k : AnalyticTrace v) :
    AnalyticTrace (fun t => u t+v t) := by
  obtain ⟨a,p,val⟩ := h
  obtain ⟨b,q,eq⟩ := k
  exact ⟨fun z => a z+b z,⟨p.1.add q.1,p.2.add q.2⟩,fun t => by simp only [val,eq]⟩
theorem pow_trace (j : ℕ) : AnalyticTrace (fun t => (diskArg t)^j) :=
  ⟨fun z => z^j,Differentiable.diffContOnCl (by fun_prop),fun _ => rfl⟩
theorem shift_trace {B : ℝ → ℂ} (ha : Summable (fun i => ‖a i‖))
    (an : AnalyticTrace (fun t => B t-wave a t)) (j : ℕ) :
    AnalyticTrace (fun t => B t*(diskArg t)^j - wave (fun i => a (i+j)) t) := by
  induction j with
  | zero => simpa using an
  | succ j ih =>
    have e := add_trace (ih.mul (pow_trace 1)) (const_trace (a j))
    convert e using 1
    funext t
    have eq : wave (fun i => a (i+j)) t * diskArg t =
        a j+wave (fun i => a (i+j.succ)) t := by
      have u : conj (diskArg t)*diskArg t = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,arg_unit];norm_num
      have v : Summable (fun i => ‖a (i+j)‖) :=
        ha.comp_injective (fun i k h => Nat.add_right_cancel h)
      unfold wave
      rw [(series v t).tsum_eq_zero_add,add_mul,←tsum_mul_right]
      congr 1
      · simp [neg,mul_assoc,u]
      · apply tsum_congr;intro i
        rw [mul_assoc,neg,neg,pow_succ (conj (diskArg t)) (i+1)]
        rw [mul_assoc,u,mul_one,show i+1+j = i+j.succ by omega]
    rw [pow_one,sub_mul,eq,pow_succ];ring
end DegreeLaw.Tail
