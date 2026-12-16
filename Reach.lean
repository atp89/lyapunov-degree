module

public import Charge

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real Balanced
open scoped ComplexConjugate
noncomputable section
namespace Pulse
theorem chart {r : ℝ} {d : ℝ → ℝ} (C : Circular r d) :
    ∃ a : ℝ, ∀ x, d x = r+DegreeLaw.arc x a := by
  obtain ⟨a,h⟩ := C.chart
  refine ⟨a, fun x => ?_⟩
  have v := h (center (x-a)) (abs_le.mp (principal (x-a)))
  have e : center (x-a)+a = x + wind (x-a) • (2*π) := by
    unfold center;rw [zsmul_eq_mul];ring
  rw [e,C.periodic.zsmul _ x] at v
  exact v
variable {m : ℕ} {g : Geometry (Fin m)} {r C c T ε : ℝ} {a b : ℕ → ℂ}
theorem distance (g : Geometry (Fin m)) (x y : ℝ) :
    g.D x ≤ g.D y+DegreeLaw.arc x y := by
  obtain ⟨a,h⟩ := chart (g.circ (g.j y))
  have p := g.near x (g.j y)
  have f : g.d x (g.j y) = _ := h x
  have f' : g.D y = _ := h y
  have aux : g.D x ≤ g.d x (g.j y) := p;linarith [arc_tri x y a]
theorem arg_eq (t : ℝ) : diskArg t = circle (2*t) := by
  unfold diskArg circle
  rw [sq,←Complex.exp_add];congr 1;push_cast;ring
theorem arc_chord (t s : ℝ) :
    DegreeLaw.arc (2*t) s ≤ π/2*‖1-circle s*pt t‖ := by
  have form : circle s*pt t = circle (s-2*t) := by
    apply mul_right_cancel₀ (norm_pos_iff.mp (show 0 < ‖diskArg t‖ by rw [arg_unit];norm_num))
    rw [mul_assoc,pt,mul_comm (conj (diskArg t)),Complex.mul_conj,Complex.normSq_eq_norm_sq,arg_unit]
    simp only [one_pow,Complex.ofReal_one,mul_one,arg_eq]
    unfold circle
    rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [form,arc_symm]
  let x := s-2*t
  have e : ‖1-circle x‖^2 = 2-2*cos x := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,circle_unit,one_mul,
      Complex.conj_re]
    unfold circle
    rw [Complex.exp_ofReal_mul_I_re];ring
  have a := Real.cos_le_one_sub_mul_cos_sq (principal x)
  rw [show cos (center x) = cos x from cos_add_int_mul_two_pi _ _] at a
  change |center x| ≤ π/2*‖1-circle x‖
  have h : 2/π^2*center x^2 ≤ 1-cos x := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  have p : 0 ≤ π/2*‖1-circle x‖ := by positivity
  nlinarith only [h,p,abs_nonneg (center x),sq_abs (center x),congrArg (fun z : ℝ => π^2*z) e]
def slot (g : Geometry (Fin m)) (ε t : ℝ) := ε*g.D (2*t)/(2+π*ε)
theorem slot_pos (g : Geometry (Fin m)) (pe : 0 < ε) (t : ℝ) : 0 < slot g ε t :=
  div_pos (mul_pos pe (posD g _)) (by positivity)
theorem reach (P : Packet g r C c T ε a)
    (rad : ∀ s, P.z s = (‖P.z s‖:ℂ)*circle s) (t s : ℝ) :
    slot g ε t ≤ ‖1-P.z s*pt t‖ := by
  have pe := P.ep
  have p := inside P s
  have gap : 1-‖P.z s‖ ≤ ‖1-P.z s*pt t‖ := by
    simpa [norm_mul,uone] using norm_sub_norm_le (1:ℂ) (P.z s*pt t)
  have d : ε*g.D s ≤ 2*‖1-P.z s*pt t‖ := by
    nlinarith only [gap,depth P s,mul_le_mul_of_nonneg_right (P.small s) (sub_nonneg.mpr p.le)]
  have h : ‖P.z s*pt t-circle s*pt t‖ = 1-‖P.z s‖ := by
    rw [←sub_mul,norm_mul,uone,mul_one,norm_sub_rev]
    conv_lhs => rhs; rhs;rw [rad s]
    rw [←one_sub_mul,norm_mul,circle_unit,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr p.le)]
  have q := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (P.z s*pt t) (circle s*pt t)
  rw [h] at q
  have u : g.D (2*t) ≤ g.D s+π*‖1-P.z s*pt t‖ := by
    linarith only [distance g (2*t) s,arc_chord t s,
      mul_le_mul_of_nonneg_left (show ‖1-circle s*pt t‖ ≤ 2*‖1-P.z s*pt t‖ by linarith) pi_pos.le]
  unfold slot
  rw [div_le_iff₀ (by positivity)]
  linarith only [d,mul_le_mul_of_nonneg_left u pe.le]
end Pulse
