module

public import WindowSize

@[expose] public section

open Real OneWindow Collision Metric Set Finset
open Balanced (L Geometry)
open scoped ComplexConjugate
noncomputable section
namespace Soft
variable {m : ℕ} (g : Geometry (Fin m)) {K e : ℝ} {F : ℂ → ℂ}
def reflect (F : ℂ → ℂ) (z : ℂ) := conj (F (conj z))
theorem reflected {s : ℝ} {z : ℂ} (h : z ∈ region g e s) : conj z ∈ region g e s := by
  rw [region,mem_ball] at *
  rwa [←Complex.conj_ofReal s,Complex.dist_conj_conj]
theorem localRef (h : Local g e F) : Local g e (reflect F) := by
  constructor
  · intro z;rw [reflect,map_add,Complex.conj_ofReal,h.1];rfl
  · intro s z hz
    have d := ((h.2 s).differentiableAt (isOpen_ball.mem_nhds (reflected g hz))).conj_conj
    rw [starRingEnd_self_apply] at d
    exact d.differentiableWithinAt
theorem smallRef (h : small g e F) : small g e (reflect F) := by
  intro s z hz
  rw [reflect,reflect,Complex.conj_ofReal,←map_sub,Complex.norm_conj,Complex.norm_conj]
  exact h s _ (reflected g hz)
theorem width (m : ℕ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      short m (tolerance e) ∧ 2*e*(1+π) ≤ 1 := by
  have hc : ContinuousAt (fun e => (1+tolerance e)^(4*m)) 0 := by unfold tolerance; fun_prop
  have h := hc.eventually_lt (continuousAt_const (y:=(1:ℝ)+1/8)) (by simp [tolerance])
  obtain ⟨d,pd,hd⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (d/2) (1/(2*(1+π))),by positivity,?_⟩
  intro e pe he
  rw [le_min_iff] at he
  exact ⟨(hd (y:=e) (by rw [Real.dist_eq,sub_zero,abs_of_pos pe];linarith [he.1])).le,
    by linarith [(le_div_iff₀ (by positivity : 0 < 2*(1+π))).mp he.2]⟩
structure Narrow (g : Geometry (Fin m)) (e : ℝ) : Prop where
  hr : ∀ i,g.r i ≤ 1
  pe : 0 < e
  st : short m (tolerance e)
  cap : 2*e*(1+π) ≤ 1
variable {g}
theorem distanceCap (h : Narrow g e) (s : ℝ) : 2*e*g.D s ≤ 1 := by
  have b : g.D s ≤ 1+π := by
    unfold Geometry.D;rw [chart];exact add_le_add (h.hr _) (DegreeLaw.principal _)
  exact (mul_le_mul_of_nonneg_left b (by have := h.pe;positivity)).trans h.cap
theorem winMove (h : Narrow g e) (K : ℝ) (s : ℝ) {z : ℂ} (hz : z ∈ region g e s) :
    (∏ i,den (center g) g.r i (tone z))^4 ≠ 0 ∧ ‖win g K z-win g K s‖ ≤ ‖win g K s‖/2 := by
  have f := factors g h.hr h.pe s (distanceCap h s) hz
  exact stableFraction (center g) g.r (fun i => (g.circ i).pos) (circle_unit s)
    (by have := h.pe;unfold tolerance;positivity) h.st (fun i => (f i).1) (fun i => (f i).2) (K/g.n)
theorem winLocal (h : Narrow g e) (K : ℝ) : Local g e (win g K) := by
  constructor
  · intro z;unfold win;rw [toneP]
  · intro s z hz
    have d1 : Differentiable ℂ (fun u => ((K/g.n:ℝ):ℂ)*numerator (center g) g.r (tone u)) := by
      unfold numerator den twin tone;fun_prop
    have d2 : Differentiable ℂ (fun u => (∏ i, den (center g) g.r i (tone u))^4) := by
      unfold den tone;fun_prop
    exact ((d1 z).div (d2 z) (winMove h K s hz).1).differentiableWithinAt
theorem winWindow (h : Narrow g e) (pk : 1 ≤ K) :
    Window g e K (lowerC m) (win g K) (reflect (win g K)) := by
  have hv := winLocal h K
  have hs : small g e (win g K) := fun s _ hz => (winMove h K s hz).2
  exact ⟨pk,by unfold lowerC;positivity,fun s => (winSize g h.hr (zero_lt_one.trans_le pk) s).1,
    hv,localRef g hv,hs,smallRef g hs,fun s => by simp [reflect]⟩
theorem winTrace (g : Geometry (Fin m)) (K : ℝ) : AnalyticTrace (restrict (win g K)) := by
  apply rationalTrace (center g) g.r (fun i => (g.circ i).pos) (K/g.n)
  intro t;rw [Pulse.arg_eq];rfl
end Soft
