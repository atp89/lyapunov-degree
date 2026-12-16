module
public import Pivots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

private def momentsN (n : ℕ) (C z t : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => ⟨z,-t⟩
  | i+2 => (2*z-I*(C:ℂ)*(i+1:ℕ)/n)*momentsN n C z t (i+1) - momentsN n C z t i

private def allM (n : ℕ) (C z t : ℝ) : ℤ → ℂ
  | .ofNat i => momentsN n C z t i
  | .negSucc i => conj (momentsN n C z t (i+1))

private theorem herm (n : ℕ) (C z t : ℝ) (i : ℤ) :
    allM n C z t (-i) = conj (allM n C z t i) := by
  match i with
  | .ofNat 0 => change (1:ℂ) = conj 1; simp
  | .ofNat (_+1) => rfl
  | .negSucc i => exact (starRingEnd_self_apply (momentsN n C z t (i+1))).symm

public theorem seed (n : ℕ) (C z t : ℝ) :
    ∃ M : Mean, RealM M ∧ M 1 = 1 ∧ Moments n C z M ∧ -(M (Z 1)).im = t := by
  obtain ⟨M,g,h⟩ := realPrescribe _ (herm n C z t)
  have one : M 1 = 1 := by rw [←z0,h]; rfl
  have first : M (Z 1) = ⟨z,-t⟩ := h _
  refine ⟨M,g,one,?_,by rw [first]; simp⟩
  have step (i : ℕ) :
      M (Z ((i:ℤ)+1+1)) + M (Z i) =
        (2*z-I*(C:ℂ)*((i+1:ℕ):ℂ)/n)*M (Z ((i:ℤ)+1)) := by
    rw [h,h,h,←Nat.cast_succ,←Nat.cast_succ]
    change momentsN n C z t (i+2) + momentsN n C z t i = _ * momentsN n C z t (i+1)
    rw [momentsN,sub_add_cancel]
  intro j _ _
  rw [add_mul,map_add,zmul,zmul]
  match j with
  | .ofNat 0 =>
    change M (Z (1+0)) + M (Z (-1+0)) = (2*z-I*(C:ℂ)*(0:ℤ)/n)*M (Z 0)
    rw [add_zero,add_zero,←zstar,g,first,z0,one]; simp
    apply Complex.ext <;> simp <;> ring
  | .ofNat (i+1) =>
    change M (Z (1+((i+1:ℕ):ℤ))) + M (Z (-1+((i+1:ℕ):ℤ))) =
      (2*z-I*(C:ℂ)*(((i+1:ℕ):ℤ):ℂ)/n)*M (Z ((i+1:ℕ):ℤ))
    rw [add_comm 1,show -1+((i+1:ℕ):ℤ) = i by omega,Int.cast_natCast,Nat.cast_succ (R:=ℤ)]
    exact step i
  | .negSucc i =>
    have d := congrArg (fun c : ℂ => conj c) (step i)
    simp only [map_add,map_sub,map_mul,map_div₀,map_ofNat,conj_ofReal,conj_I,map_natCast,
      ←g _,zstar] at d
    rw [add_comm,show -1+Int.negSucc i = -((i:ℤ)+1+1) by omega,
      show 1+Int.negSucc i = -(i:ℤ) by omega,d,
      show Int.negSucc i = -((i:ℤ)+1) by omega]
    push_cast; ring

public theorem fixedDegree {n : ℕ} {C z : ℝ} (hn : 0 < n) :
    ¬ HasResidual (2*n) C z ↔ Orbit n (linearRate C n) z := by
  rw [dualIff hn]
  constructor
  · rintro ⟨M,g,one,mom,pd⟩
    obtain ⟨s,a,b,c,d⟩ := (pdOrbit g one mom).mp pd
    exact ⟨s,a,by rw [b],c,d⟩
  · rintro ⟨s,a,b,c,d⟩
    obtain ⟨M,g,one,mom,t⟩ := seed n C z (s 1).2
    exact ⟨M,g,one,mom,(pdOrbit g one mom).mpr ⟨s,a,by rw [t]; exact Prod.ext b rfl,c,d⟩⟩

public theorem alternative {C : ℝ} (hc : 0 < C) : Alternative C := by
  intro n z hn hz
  have k : 0 < 2*n := by omega
  constructor
  · intro w o
    exact (fixedDegree hn).mpr o (weak_to_res k hc hz w)
  · intro no
    apply res_to_pos k hc hz
    exact of_not_not fun h => no ((fixedDegree hn).mp h)

/-- The attained minimum over all strict polynomial certificates, with uniform
two-sided estimates. The degree is permitted to include mixed slices. -/
public theorem degree_law (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ (m C w d : ℝ), 0 ≤ m → 2*a ≤ 1-m → a ≤ (1-m)^3 →
      0 < C → C^2 = 4*(1-m)^3 → 0 ≤ w → w^2 = m^3 → 0 < d → d ≤ 1 →
      ∃ D : ℕ, Strict D C (w+d) ∧ (∀ j, Strict j C (w+d) → D ≤ j) ∧
        lo*(d^2+m^3) ≤ d^10*(D:ℝ)^8 ∧
        d^10*(D:ℝ)^8 ≤ hi*(d^2+m^3) := by
  obtain ⟨lo,hi,lp,hp,f⟩ := degree_of_alternative a ha ha1
  refine ⟨lo,hi,lp,hp,?_⟩
  intro m C w d hm margin floorQ hc rel hw eq hd du
  exact f m C w d hm margin floorQ hc rel hw eq hd du (alternative hc)

end
end Cubic
