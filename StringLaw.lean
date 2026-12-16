module
public import Parts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

variable {j n : ℕ} {p q s t : F} {M : Mean} {C z : ℝ} {r w u : ℂ} {h H : ℝ}

public theorem backward (g : RealM M) (old : OP M j q t u H) (o : OP M (j+1) p s r h)
    (ep : p = Z 1*q + K r*t) (es : s = t + K (conj r)*(Z 1*q))
    (e : ip M (Z 1*p) s = -w*h) :
    ip M p (Z 1*s) = ((1-normSq r)*u - r^2*conj w)*h := by
  have a : ip M p (Z 1*q) = h := by
    have d : Low (j+1) (p-Z 1*q) := by
      rw [ep,add_sub_cancel_left]; exact (old.b.scale r).up le_rfl (by omega)
    have f := o.orth _ d
    rw [iRsub,o.norm] at f
    exact (sub_eq_zero.mp f).symm
  have b : ip M p (Z 1*t) = u*h := by
    have d := o.orth _ (minusZ old.rev)
    rw [mul_sub,mul_left_comm (Z 1) (K _),iRsub,iRk,starRingEnd_self_apply,a] at d
    exact sub_eq_zero.mp d
  have c : ip M p (Z 1*p) = -r*conj w*h := by
    rw [iSym g,o.upP,e,map_mul,starRingEnd_self_apply,map_mul,map_neg,conj_ofReal]; ring
  have d : Z 1*q = p-K r*t := by rw [ep,add_sub_cancel_right]
  rw [es,d,mul_add,mul_left_comm (Z 1) (K _),mul_sub,mul_left_comm (Z 1) (K _),
    iRadd,iRk,iRsub,iRk,starRingEnd_self_apply,b,c,←mul_conj]; ring

@[expose] public def pair (c : ℂ) : ℝ × ℝ := (c.re,c.im)
public theorem plen (c : ℂ) : len2 (pair c) = normSq c := by
  simp only [len2,pair,normSq_apply]; ring
public theorem stringLaw (mom : Moments n C z M) (g : RealM M) (l : j < n)
    (old : OP M j q t u H) (o : OP M (j+1) p s r h) (pos : 0 < h)
    (ep : p = Z 1*q + K r*t) (es : s = t + K (conj r)*(Z 1*q))
    (e : ip M (Z 1*p) s = -w*h) :
    Tests (pair u) (pair r) (pair w) z (linearRate C n j) := by
  refine ⟨diagonal mom g l o e pos,?_⟩
  have eq := offDiag mom g l o e
  rw [backward g old o ep es e,←add_mul] at eq
  have nn : (h:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have d := (mul_right_cancel₀ nn eq).symm
  have rel : I*(C:ℂ)*((j+1:ℕ):ℂ)/n = I*↑(linearRate C n j) := by
    unfold linearRate; push_cast; ring
  rw [rel,show (1:ℂ)-↑(normSq r) = ↑(1-normSq r) by push_cast; rfl] at d
  have re := congrArg Complex.re d
  have im := congrArg Complex.im d
  rw [plen]
  simp only [pow_two,mul_re,mul_im,add_re,add_im,sub_re,sub_im,neg_re,neg_im,
    ofReal_re,ofReal_im,conj_re,conj_im,re_ofNat,im_ofNat,I_re,I_im] at re im
  simp only [pair]
  constructor <;> linarith

end
end Cubic
