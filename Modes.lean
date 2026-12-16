module

public import Traces
public import LiftDisk

@[expose] public section

open Real Cubic
noncomputable section
namespace Collision
variable {k j : ℕ} {u v : ℝ → ℝ}
theorem slice_add (a : Slice k u) (b : Slice k v) : Slice k (fun t => u t + v t) := by
  obtain ⟨_,_,f,rfl⟩ := slice_form a
  obtain ⟨_,_,g,rfl⟩ := slice_form b
  exact form_slice (f.add g)
theorem slice_sub (a : Slice k u) (b : Slice k v) : Slice k (fun t => u t - v t) := by
  obtain ⟨_,_,g,rfl⟩ := slice_form b
  have n := form_slice ((Form.const (-1)).mul g)
  simp only [zero_add,neg_one_mul] at n
  simpa only [sub_eq_add_neg] using slice_add a n
theorem slice_mul (a : Slice k u) (b : Slice j v) : Slice (k+j) (fun t => u t * v t) := by
  obtain ⟨_,_,f,rfl⟩ := slice_form a
  obtain ⟨_,_,g,rfl⟩ := slice_form b
  exact form_slice (f.mul g)
theorem pad (a : Slice k u) : Slice (k+2) u := by
  have q : Slice 2 (fun _ => 1) := by
    have r := form_slice ((Form.X.mul Form.X).add (Form.Y.mul Form.Y))
    simpa only [←sq,cos_sq_add_sin_sq] using r
  simpa only [mul_one] using slice_mul a q

theorem harmonic (a : ℂ) (k : ℕ) :
    Slice k (fun t => (a * circle t ^ k).re) ∧
    Slice k (fun t => (a * circle t ^ k).im) := by
  induction k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact ⟨form_slice (Form.const _),form_slice (Form.const _)⟩
  | succ k ih =>
    have c := form_slice Form.X
    have s := form_slice Form.Y
    simp only [pow_succ,←mul_assoc,Complex.mul_re,Complex.mul_im,circle,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] at ih ⊢
    exact ⟨slice_sub (slice_mul ih.1 c) (slice_mul ih.2 s),
      slice_add (slice_mul ih.1 s) (slice_mul ih.2 c)⟩
end Collision
