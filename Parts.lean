module
public import Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

private inductive Euler (j : ℕ) : F → F → Prop where
  | zero : Euler j 0 0
  | mono (i : ℤ) (l : 0 ≤ i) (h : i ≤ j) : Euler j (Z i) (K i*Z i)
  | add {p q d e} : Euler j p d → Euler j q e → Euler j (p+q) (d+e)
  | scale (c : ℂ) {p d} : Euler j p d → Euler j (K c*p) (K c*d)

variable {j n : ℕ} {p q d f s : F} {M : Mean} {C z : ℝ} {r w : ℂ} {h : ℝ}

private theorem diffP (a : AP j p) : ∃ d, Euler j p d := by
  induction a with
  | zero => exact ⟨_,.zero⟩
  | mono i u v => exact ⟨_,.mono _ u v⟩
  | add _ _ u v => exact ⟨_,.add u.choose_spec v.choose_spec⟩
  | scale c _ u => exact ⟨_,.scale c u.choose_spec⟩

private theorem ends (a : Euler j p d) : Tail j d ∧ Low j (d-K j*p) := by
  induction a with
  | zero => exact ⟨.zero,by simp; exact .zero⟩
  | mono i u v =>
    constructor
    · by_cases c : i = 0
      · simp [c]; exact .zero
      exact .scale _ (.mono _ (by omega) v)
    · by_cases c : i = j
      · simp [c]; exact .zero
      exact .sub (.scale _ (.mono _ u (by omega))) (.scale _ (.mono _ u (by omega)))
  | add _ _ u v =>
    rw [mul_add,add_sub_add_comm]; exact ⟨u.1.add v.1,u.2.add v.2⟩
  | scale c _ u =>
    rw [mul_left_comm (K j),←mul_sub]; exact ⟨u.1.scale c,u.2.scale c⟩

private theorem parts (mom : Moments n C z M) (l : j ≤ n) (a : Euler j p d) (b : Euler j q f) :
    ip M (Z 1*p) q + ip M p (Z 1*q) =
      2*z*ip M p q - I*(C:ℂ)/n*(ip M d q-ip M p f) := by
  induction a with
  | zero => simp [ip]
  | add _ _ u v =>
    simp only [mul_add,iAdd]
    linear_combination u + v
  | scale c _ u =>
    rw [mul_left_comm (Z 1)]
    simp only [iK]; linear_combination c*u
  | mono i hi bi =>
    induction b with
    | zero => simp [ip]
    | add _ _ u v =>
      simp only [mul_add,iRadd]
      linear_combination u+v
    | scale c _ u =>
      rw [mul_left_comm (Z 1)]
      simp only [iRk]; linear_combination (conj c)*u
    | mono k hk bk =>
      have m := mom (i + -k) (by omega) (by omega)
      rw [←zmul,add_mul,map_add] at m
      rw [iK,iRk,map_intCast]
      simp only [ip,star_mul,zstar]
      rw [mul_assoc (Z 1),←mul_assoc (Z i),mul_comm _ (Z (-1))]
      push_cast at m
      linear_combination m

public theorem diagonal (mom : Moments n C z M) (g : RealM M) (l : j ≤ n)
    (o : OP M j p s r h) (e : ip M (Z 1*p) s = -w*h) (pos : 0 < h) :
    r.re*w.re+r.im*w.im = -z := by
  obtain ⟨d,a⟩ := diffP o.a
  have eq := parts mom l a a
  have u := o.orth _ (ends a).2
  rw [iRsub,iRk,map_natCast,o.norm] at u
  rw [o.upP,e,iSym g d p,sub_eq_zero.mp u, map_mul,map_natCast,conj_ofReal,
    sub_self,mul_zero,sub_zero,iSym g p (Z 1*p),o.upP,e,o.norm] at eq
  have t := congrArg Complex.re eq
  simp only [add_re,conj_re,mul_re,mul_im,neg_re,neg_im,ofReal_re,ofReal_im,conj_im,
    re_ofNat,im_ofNat] at t
  apply mul_right_cancel₀ pos.ne'
  linarith

public theorem offDiag (mom : Moments n C z M) (g : RealM M) (l : j ≤ n)
    (o : OP M j p s r h) (e : ip M (Z 1*p) s = -w*h) :
    -w*h + ip M p (Z 1*s) = (2*z + I*(C:ℂ)*j/n)*r*h := by
  obtain ⟨d,a⟩ := diffP o.a
  obtain ⟨f,b⟩ := diffP o.b
  have eq := parts mom l a b
  have u := o.orth _ (ends b).2
  rw [iRsub,iRk,map_natCast,o.overlap] at u
  rw [e,o.right g (ends a).1,sub_eq_zero.mp u,o.overlap] at eq
  rw [eq]; ring

end
end Cubic
