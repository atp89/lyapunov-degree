module

public import SoftPacket

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision Pulse DegreeLaw DegreeLaw.Tail
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e a C K T r : ℝ} {V U W R : ℂ → ℂ}
def restrict (F : ℂ → ℂ) (t : ℝ) := F ((2*t:ℝ):ℂ)
def Expansion (F : ℂ → ℂ) : Prop :=
  ∃ c : ℕ → ℂ, Summable (fun j => ‖c j‖) ∧ ∀ t,
    restrict F t = (∑' j, c j * diskArg t ^ j) + DegreeLaw.Tail.wave (coeff F) t
theorem remainder {F : ℂ → ℂ} (ex : Expansion F) :
    AnalyticTrace (fun t => restrict F t - DegreeLaw.Tail.wave (coeff F) t) := by
  obtain ⟨c,sc,h⟩ := ex
  have b := trace_tsum (fun i => (const_trace (c i)).mul (pow_trace i)) sc
    (by intro i t; simp [norm_mul,norm_pow,arg_unit])
  simp only [h,add_sub_cancel_right];exact b
structure Spectrum (W R V : ℂ → ℂ) : Prop where
  conjugate : ∀ s : ℝ, R s = conj (W s)
  ordinary : AnalyticTrace (restrict W)
  first : Expansion (symA V W)
  second : Expansion (symB V W R)
def splitFrom (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (S : Spectrum W R V) :
    Split (restrict V) (fun _ : Fin 1 => restrict W) (fun _ _ => 1)
      (U0 (coeff (symA V W))) (U1 (coeff (symB V W R))) := by
  have nw (s : ℝ) : W s ≠ 0 :=
    safe L J (s:=s) (mem_ball_self (mul_pos (mul_pos (by norm_num) J.pe) (posD g s)))
  refine ⟨fun _ _ => restrict (symB V W R),1,?_,?_,fun _ => S.ordinary,?_,fun _ _ => remainder S.second⟩
  · intro i j t
    unfold restrict symB
    rw [norm_div,norm_mul,norm_pow,P.unit,L.mirror,one_pow,one_mul,div_self (norm_pos_iff.mpr (nw _)).ne']
  · intro i j t
    unfold restrict symB
    rw [S.conjugate,one_mul,mul_div_cancel₀ _ (nw _)]
  · intro i
    have eq : (fun t => (1:ℂ)*restrict V t - restrict W t * DegreeLaw.Tail.wave (U0 (coeff (symA V W)) i) t) =
        (fun t => restrict W t*(restrict (symA V W) t-DegreeLaw.Tail.wave (coeff (symA V W)) t)) := by
      funext t
      unfold U0 restrict symA
      rw [mul_sub,mul_div_cancel₀ _ (nw _),one_mul]
    rw [eq]
    exact S.ordinary.mul (remainder S.first)
theorem rationalTrace (x r : Fin m → ℝ) (pr : ∀ i, 0 < r i) (c : ℝ)
    (w : ∀ t, restrict W t = rational x r c (diskArg t)) : AnalyticTrace (restrict W) := by
  rw [funext w];exact OneWindow.analytic x r pr c
end Soft
