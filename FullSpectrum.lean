module

public import CircleModes

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e r a K T C : ℝ} {F V U W R : ℂ → ℂ}
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
theorem expansion (h : Local g e F) (pe : 0 < e) (pr : 0 < r) (tiny : ∀ s,r ≤ g.D s) :
    Expansion F := by
  obtain ⟨dn,up⟩ := both h pe pr tiny
  have sm : Summable (fourierCoeff (onCircle h pe)) := by
    apply Summable.of_nat_of_neg
    · simp only [cfPos];exact Summable.of_norm up
    · simp only [cfNeg];exact Summable.of_norm dn
  refine ⟨moment F back,up,?_⟩
  intro t
  let z : AddCircle (2*π) := ((2*t:ℝ) : AddCircle (2*π))
  let f := fun i : ℤ => fourierCoeff (onCircle h pe) i • fourier i z
  have eq : HasSum f (restrict F t) := by
    rw [restrict,←onReal h pe]
    exact has_pointwise_sum_fourier_series_of_summable (f:=onCircle h pe) sm z
  have hn : Summable (fun n : ℕ => f n) :=
    eq.summable.comp_injective (i:=fun n : ℕ => (n:ℤ)) (by intro i j h; simp only at h;omega)
  have hm : Summable (fun n : ℕ => f (-(↑n+1))) :=
    eq.summable.comp_injective (i:=fun n : ℕ => -((n:ℤ)+1)) (by intro i j h; simp only at h;omega)
  rw [←eq.tsum_eq,tsum_of_nat_of_neg_add_one hn hm]
  congr 1
  · apply tsum_congr; intro n
    change fourierCoeff (onCircle h pe) (n:ℤ) • fourier (n:ℤ) ((2*t:ℝ):AddCircle (2*π)) = _
    rw [cfPos,modeNat,smul_eq_mul,Pulse.arg_eq];rfl
  · unfold DegreeLaw.Tail.wave
    apply tsum_congr; intro n
    change fourierCoeff (onCircle h pe) (-((n:ℤ)+1)) • fourier (-((n:ℤ)+1)) ((2*t:ℝ):AddCircle (2*π)) = _
    rw [←Int.natCast_succ,cfNeg,fourier_neg,modeNat,map_pow,smul_eq_mul,DegreeLaw.Tail.neg,Pulse.arg_eq]
    rfl
theorem spectrum (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (conjugate : ∀ s : ℝ, R s = conj (W s)) (ordinary : AnalyticTrace (restrict W)) :
    Spectrum W R V :=
  ⟨conjugate,ordinary,expansion (localA P L J) J.pe J.pr J.tiny,expansion (localB P L J) J.pe J.pr J.tiny⟩
end Soft
