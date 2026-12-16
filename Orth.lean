module
public import Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

@[expose] public def ip (M : Mean) (p q : F) := M (p * star q)
public abbrev Low (j : ℕ) := Poly 0 ((j:ℤ)-1)
public abbrev Tail (j : ℕ) := Poly 1 (j:ℤ)
variable {M : Mean} {p q s t : F} {j : ℕ} {r : ℂ} {h : ℝ}

public theorem iSym (g : RealM M) (p q : F) : ip M p q = conj (ip M q p) := by
  rw [ip,ip,←g,star_mul,star_star]
public theorem iAdd (M : Mean) (p q s : F) :
    ip M (p+q) s = ip M p s + ip M q s := by rw [ip,ip,ip,add_mul,map_add]
public theorem iRadd (M : Mean) (p q s : F) :
    ip M p (q+s) = ip M p q + ip M p s := by rw [ip,ip,ip,star_add,mul_add,map_add]
public theorem iRsub (M : Mean) (p q s : F) :
    ip M p (q-s) = ip M p q - ip M p s := by rw [ip,ip,ip,star_sub,mul_sub,map_sub]
public theorem iK (M : Mean) (c : ℂ) (p q : F) :
    ip M (K c*p) q = c*ip M p q := by rw [ip,ip,mul_assoc,mk]
public theorem iRk (M : Mean) (c : ℂ) (p q : F) :
    ip M p (K c*q) = conj c*ip M p q := by
  rw [ip,ip,star_mul,kstar,←mul_assoc,mkr]
public theorem iShift (M : Mean) (p q : F) : ip M (Z 1*p) (Z 1*q) = ip M p q := by
  rw [ip,ip,star_mul,show Z 1*p*(star q*star (Z 1)) = Z 1*star (Z 1)*(p*star q) by ring,zc,one_mul]

public structure OP (M : Mean) (j : ℕ) (p s : F) (r : ℂ) (h : ℝ) : Prop where
  a : AP j p
  b : AP j s
  top : Low j (p-Z j)
  rev : Low j (s-K (conj r)*p)
  bot : Tail j (p-K r*s)
  un : Tail j (s-1)
  orth : ∀ q, Low j q → ip M p q = 0
  back : ∀ q, Tail j q → ip M s q = 0
  norm : ip M p p = h
  normS : ip M s s = h

public theorem firstOP (e : M 1 = 1) : OP M 0 1 1 1 1 := by
  have a : AP 0 1 := .one le_rfl (by omega)
  refine ⟨a,a,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp; exact .zero
  · simp; exact .zero
  · simp; exact .zero
  · rw [sub_self]; exact .zero
  · intro q b; simp [ip,b.empty (by omega)]
  · intro q b; simp [ip,b.empty (by omega)]
  · simp [ip,e]
  · simp [ip,e]

public theorem OP.ne (o : OP M j p s r h) : p ≠ 0 := by
  intro e
  have f := o.top.neg
  rw [e,zero_sub,neg_neg] at f
  exact f.indep (l:=j) (by omega) rfl

public theorem OP.left (o : OP M j p s r h) (g : RealM M) (f : Low j q) : ip M q p = 0 := by
  rw [iSym g,o.orth q f,map_zero]
public theorem OP.right (o : OP M j p s r h) (g : RealM M) (f : Tail j q) : ip M q s = 0 := by
  rw [iSym g,o.back q f,map_zero]

public theorem OP.promote (o : OP M (j+1) p s r h) (g : RealM M) (pos : 0 < h) (pd : PD j M) :
    PD (j+1) M := by
  intro q f ne
  obtain ⟨c,b⟩ := f.splitTop
  have low : AP j (q-K c*p) := by
    have u := b.sub (o.top.scale c)
    rw [mul_sub,sub_sub_sub_cancel_right] at u
    exact u.up le_rfl (by omega)
  let t := q-K c*p
  have e : q = t + K c*p := by unfold t; ring
  have a : Low (j+1) t := low.up le_rfl (by omega)
  have eq : ip M q q = ip M t t + normSq c * (h:ℂ) := by
    rw [e,iAdd,iRadd,iRadd,iRk,iK,iK,iRk,o.left g a,o.orth _ a,o.norm,←mul_conj]; ring
  change 0 < (ip M q q).re
  rw [eq,add_re,←ofReal_mul,ofReal_re]
  by_cases z : t = 0
  · have cn : c ≠ 0 := by intro b0; apply ne; rw [e,z,b0]; simp
    simpa [z,ip] using (show 0 < (M (t*star t)).re + normSq c*h by
      simpa [z] using mul_pos (normSq_pos.mpr cn) pos)
  exact add_pos_of_pos_of_nonneg (pd t low z) (mul_nonneg (normSq_nonneg _) pos.le)

public theorem plusZ (f : AP j q) : Tail (j+1) (Z 1*q) :=
  ((Poly.mono 1 le_rfl le_rfl).mul f).up (by omega) (by omega)
public theorem minusZ (f : Low j q) : Low (j+1) (Z 1*q) :=
  ((Poly.mono 1 le_rfl le_rfl).mul f).up (by omega) (by omega)

public theorem OP.test (o : OP M j p s r h) (f : AP j q) :
    ip M (Z 1*p) (Z 1*q) = ip M p q := iShift _ _ _
public theorem OP.zeroShift (o : OP M j p s r h) (f : Tail j q) :
    ip M (Z 1*p) q = 0 := by
  let a := Z (-1)*q
  have b : Low j a := ((Poly.mono (-1) le_rfl le_rfl).mul f).up (by omega) (by omega)
  have e : q = Z 1*a := by unfold a; rw [←mul_assoc,zcancel,one_mul]
  rw [e,iShift,o.orth _ b]

public theorem OP.upS (o : OP M j p s r h) :
    ip M (Z 1*p) 1 = ip M (Z 1*p) s := by
  have a := o.zeroShift o.un
  rw [iRsub] at a
  exact (sub_eq_zero.mp a).symm

public theorem OP.upP (o : OP M j p s r h) :
    ip M (Z 1*p) p = conj r * ip M (Z 1*p) s := by
  have a := o.zeroShift o.bot
  rw [iRsub,iRk] at a; exact sub_eq_zero.mp a

public theorem OP.overlap (o : OP M j p s r h) : ip M p s = r*h := by
  have a := o.orth _ o.rev
  rw [iRsub,iRk,starRingEnd_self_apply,o.norm] at a; exact sub_eq_zero.mp a

end
end Cubic
