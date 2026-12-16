module
public import Orth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

variable {M : Mean} {p q s t : F} {j : ℕ} {r w : ℂ} {h : ℝ}

private theorem nextA (o : OP M j p s r h) (e : ip M (Z 1*p) s = -w*h)
    (f : Low (j+1) q) : ip M (Z 1*p+K w*s) q = 0 := by
  induction f with
  | zero => simp [ip]
  | mono i a b =>
    rw [iAdd,iK]
    by_cases c : i = 0
    · have h1 := o.back _ o.un
      rw [iRsub,o.normS] at h1
      rw [c,z0,o.upS,e,←sub_eq_zero.mp h1]; ring
    have d : Tail j (Z i) := .mono i (by omega) (by omega)
    rw [o.back _ d,o.zeroShift d]; ring
  | add _ _ u v => rw [iRadd,u,v,add_zero]
  | scale _ _ u => rw [iRk,u,mul_zero]

private theorem nextB (o : OP M j p s r h) (g : RealM M) (e : ip M (Z 1*p) s = -w*h)
    (f : Tail (j+1) q) : ip M (s+K (conj w)*(Z 1*p)) q = 0 := by
  let t := Z (-1)*q
  have b : AP j t := ((Poly.mono (-1) le_rfl le_rfl).mul f).up (by omega) (by omega)
  obtain ⟨c,u⟩ := b.splitTop
  have v := u.sub (o.top.scale c)
  rw [mul_sub,sub_sub_sub_cancel_right] at v
  have a : Tail j (Z 1*(t-K c*p)) :=
    ((Poly.mono 1 le_rfl le_rfl).mul v).up (by omega) (by omega)
  have eq : q = Z 1*(t-K c*p) + K c*(Z 1*p) := by
    rw [mul_sub,mul_left_comm (Z 1) (K c),sub_add_cancel]
    unfold t; rw [←mul_assoc,zcancel,one_mul]
  have rev : ip M s (Z 1*p) = -conj w*h := by rw [iSym g,e,map_mul,map_neg,conj_ofReal]
  rw [eq,iRadd,iRk,iAdd,iAdd,iK,iK,o.back _ a,o.zeroShift a,rev,iShift,o.norm]; ring

public theorem advance (o : OP M j p s r h) (g : RealM M) (e : ip M (Z 1*p) s = -w*h) :
    OP M (j+1) (Z 1*p+K w*s) (s+K (conj w)*(Z 1*p)) w (h*(1-normSq w)) := by
  have x := plusZ o.a
  have u : AP (j+1) (Z 1*p) := x.up (by omega) le_rfl
  have v : AP (j+1) s := o.b.up le_rfl (by omega)
  have a : Low (j+1) s := o.b.up le_rfl (by omega)
  have rev : ip M s (Z 1*p) = -conj w*h := by rw [iSym g,e,map_mul,map_neg,conj_ofReal]
  refine ⟨u.add (v.scale _),v.add (u.scale _),?_,?_,?_,?_,fun _ => nextA o e,
    fun _ => nextB o g e,?_,?_⟩
  · have f := (minusZ o.top).add (a.scale w)
    rw [mul_sub,zmul,add_comm (1:ℤ),←Nat.cast_succ,sub_add_eq_add_sub] at f
    exact f
  · rw [mul_add,add_comm s,add_sub_add_left_eq_sub]
    exact a.sub ((a.scale w).scale _)
  · rw [mul_add,add_comm (Z 1*p),add_sub_add_left_eq_sub]
    exact x.sub ((x.scale _).scale _)
  · rw [add_sub_right_comm]
    exact (o.un.up le_rfl (by omega)).add (x.scale _)
  · simp only [iAdd,iRadd,iK,iRk,iShift,e,rev,o.normS,o.norm,ofReal_mul,ofReal_sub,
      ofReal_one,←mul_conj]; ring
  · simp only [iAdd,iRadd,iK,iRk,iShift,e,rev,o.normS,o.norm,ofReal_mul,ofReal_sub,
      ofReal_one,←mul_conj,starRingEnd_self_apply]; ring

end
end Cubic
