module

public import FieldLaw
public import Lifted

@[expose] public section

open Real Collision Finset
noncomputable section
namespace DegreeLaw
def cover (m : ℕ) (u t : ℝ) := m*t+u
variable {k m : ℕ} {u : ℝ}
theorem round_cover (m : ℕ) (u : ℝ) :
    Slice m (fun t => cos (cover m u t)) ∧ Slice m (fun t => sin (cover m u t)) := by
  have e (t : ℝ) : circle u * circle t^m = circle (cover m u t) := by
    unfold circle cover
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    push_cast;ring_nf
  have h := harmonic (circle u) m
  simp only [e] at h
  simpa only [circle,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] using h
theorem compose_form (m : ℕ) (u : ℝ) {a b : FieldFn} (f : Cubic.Form k a b) :
    Slice (m*k) (fun t => a (cos (cover m u t)) (sin (cover m u t))) := by
  induction f with
  | zero k => exact form_slice (Cubic.Form.zero _)
  | const x => rw [mul_zero];exact form_slice (Cubic.Form.const _)
  | X => rw [mul_one];exact (round_cover m u).1
  | Y => rw [mul_one];exact (round_cover m u).2
  | add _ _ p q => exact slice_add p q
  | mul _ _ p q => rw [mul_add];exact slice_mul p q

theorem pullback {G : ℝ → ℝ} (hm : 0 < m) (u : ℝ) (h : Hom G k true) :
    Hom (fun t => G (cover m u t)) (m*k) true := by
  obtain ⟨p,hp,pos,strict⟩ := h
  have sp : Slice (m*k) (fun t => p (cover m u t)) := by
    obtain ⟨a,b,f,e⟩ := slice_form hp
    rw [e];exact compose_form m u f
  refine ⟨_,sp,fun t => pos _,?_⟩
  intro t
  have v : HasDerivAt (cover m u) (m:ℝ) t := by
    have w := (((hasDerivAt_id' t).const_mul (m:ℝ)).add_const u)
    rw [mul_one] at w
    exact w
  have e : HasDerivAt (fun z => p (cover m u z)) (deriv p (cover m u t)*m) t :=
    (hp.2 _).hasDerivAt.comp t v
  have s : Collision.drift G k p (cover m u t) < 0 := strict _
  simp only [Collision.drift,ite_true,e.deriv,Nat.cast_mul] at s ⊢
  linarith only [mul_neg_of_pos_of_neg (by positivity : 0 < (m:ℝ)) s]

namespace Pair
theorem amplitude (a b : ℝ) : 0 ≤ 2*quad a b ∧ 2*quad a b ≤ 1 := by
  have pn := norm_pos a b
  unfold quad
  refine ⟨by positivity,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ pn,one_mul]
  unfold normA
  nlinarith only [sq_nonneg ((1-b)^2-1),mul_nonneg (sq_nonneg (1-b)) (sq_nonneg (cos a))]
theorem dominates {a b d : ℝ} (small : |lin a b| ≤ d/2) (t : ℝ) :
    drift a b d t ≤ lifted (2*quad a b) (d/2) (cover 2 (π/4) t) := by
  have e : 2*cover 2 (π/4) t = 4*t+π/2 := by unfold cover;push_cast;ring
  rw [lifted,e,cos_add_pi_div_two,drift]
  have z : |-lin a b * sin (2*t)| ≤ d/2 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans small
  linarith [(abs_le.mp z).2]

theorem near_upper :
    ∃ B : ℝ, 0 < B ∧ ∀ a b d : ℝ, 0 < d → d ≤ 1 → |lin a b| ≤ d/2 →
    ∃ j : ℕ, Cert (drift a b d) j ∧ (j:ℝ)*d ≤ B := by
  obtain ⟨C,hc,law⟩ := critical_estimates
  refine ⟨4*(2*(C+2)+1),by linarith,?_⟩
  intro a b d hd cap small
  let y := 2*(C+2)/d
  let n := ⌈y⌉₊
  have py : 0 < y := div_pos (by linarith) hd
  have lo : y ≤ (n:ℝ) := Nat.le_ceil y
  have hi : (n:ℝ) < y+1 := Nat.ceil_lt_add_one py.le
  have pn : 0 < n := by exact_mod_cast py.trans_le lo
  have e : y*d = 2*(C+2) := div_mul_cancel₀ _ hd.ne'
  have pay : C+1 < n*(d/2) := by linarith [mul_le_mul_of_nonneg_right lo hd.le]
  have h := round_up hc law pn (amplitude a b).1 (amplitude a b).2 pay
  have g := compare_hom (dominates small) (pullback (m:=2) (by decide) (π/4) h)
  refine ⟨_,homogeneous (by omega : 0 < 2*(2*n)) g,?_⟩
  push_cast;linarith [mul_lt_mul_of_pos_right hi hd]
end Pair
end DegreeLaw
