module
public import Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

public theorem zd (i : ℤ) (x : ℝ) :
    HasDerivAt (Z i) (Z i x * (2*i*I)) x := by
  have g := ((((hasDerivAt_id' x).ofReal_comp.const_mul ((2*i:ℤ):ℂ)).mul_const I).cexp)
  unfold Z e
  simpa only [ofReal_one,mul_one,Int.cast_mul,Int.cast_ofNat] using g

public theorem Poly.diff {a b} {p : F} (h : Poly a b p) : Differentiable ℝ p := by
  induction h with
  | zero => exact differentiable_const _
  | mono i _ _ => exact fun x => (zd i x).differentiableAt
  | add _ _ u v => exact u.add v
  | scale c _ u => exact u.const_mul c

public theorem Poly.per {a b} {p : F} (h : Poly a b p) :
    Function.Periodic p (2*Real.pi) := by
  induction h with
  | zero => exact fun _ => rfl
  | mono i _ _ =>
    intro x
    unfold Z e
    rw [ofReal_add,ofReal_mul,ofReal_ofNat,mul_add,add_mul,exp_add,mul_assoc _ (2*(Real.pi:ℂ)) I,
      exp_int_mul_two_pi_mul_I,mul_one]
  | add _ _ u v => exact u.add v
  | scale c _ u => exact fun x => by rw [Pi.mul_apply,Pi.mul_apply,u x]; rfl

private theorem shiftAP {k : ℕ} {u v} (h : Form k u v) :
    AP k (e k * fromR (traceFn u)) := by
  induction h with
  | zero k =>
    rw [show fromR (traceFn (fun _ _ => 0)) = 0 by funext; simp [fromR,traceFn],mul_zero]
    exact .zero
  | const a =>
    rw [Nat.cast_zero,e0,one_mul]; exact Poly.cn a le_rfl (by simp)
  | X =>
    have eq : e 1 * fromR (traceFn (fun x _ => x)) =
        K (1/2) * (Z 1 + 1) := by
      change _ = _ * (e (1+1) + 1)
      rw [←emul,←e0,←add_neg_cancel (1:ℤ),←emul]
      funext t
      simp only [Pi.mul_apply,Pi.add_apply,fromR,traceFn,e1,eneg1,K]; ring
    rw [Nat.cast_one,eq]
    exact .scale _ (.add (.mono _ (by omega) (by omega)) (.one le_rfl (by omega)))
  | Y =>
    have eq : e 1 * fromR (traceFn (fun _ y => y)) =
        K ((2*I)⁻¹) * (Z 1 - 1) := by
      change _ = _ * (e (1+1) - 1)
      rw [←emul,←e0,←add_neg_cancel (1:ℤ),←emul]
      funext t
      simp only [Pi.mul_apply,Pi.sub_apply,fromR,traceFn,e1,eneg1,K]
      field_simp; ring
    rw [Nat.cast_one,eq]
    exact .scale _ (.sub (.mono _ (by omega) (by omega)) (.one le_rfl (by omega)))
  | @add k u v t w _ _ f g =>
    rw [show fromR (traceFn (fun x y => u x y+t x y)) =
      fromR (traceFn u)+fromR (traceFn t) by funext; exact ofReal_add _ _,mul_add]
    exact .add f g
  | @mul j k u v t w _ _ f g =>
    rw [show fromR (traceFn (fun x y => u x y*t x y)) =
      fromR (traceFn u)*fromR (traceFn t) by funext; exact ofReal_mul _ _,
      Nat.cast_add,←emul,mul_mul_mul_comm]
    exact (f.mul g).up (by omega) (by omega)

public theorem bandTrace {n : ℕ} {u v} (h : Form (2*n) u v) :
    Band n (fromR (traceFn u)) := by
  have g := shiftAP h
  rw [Nat.cast_mul,Nat.cast_ofNat,←Z] at g
  have a := (Poly.mono (-(n:ℤ)) le_rfl le_rfl).mul g
  rw [←mul_assoc,zmul,neg_add_cancel,z0,one_mul] at a
  exact a.up (by omega) (by omega)

@[expose] public def Shape (k : ℕ) (p : ℝ → ℝ) := ∃ u v, Form k u v ∧ traceFn u = p
@[expose] public def Rep (k : ℕ) (p : F) := Shape k (ReF p) ∧ Shape k (ImF p)
variable {k j : ℕ} {p q : ℝ → ℝ}
public theorem Shape.add (h : Shape k p) (g : Shape k q) : Shape k (p+q) := by
  obtain ⟨u,v,f,rfl⟩ := h
  obtain ⟨a,b,t,rfl⟩ := g
  exact ⟨_,_,f.add t,rfl⟩
public theorem Shape.mul (h : Shape k p) (g : Shape j q) : Shape (k+j) (p*q) := by
  obtain ⟨u,v,f,rfl⟩ := h
  obtain ⟨a,b,t,rfl⟩ := g
  exact ⟨_,_,f.mul t,rfl⟩
public theorem Shape.scale (h : Shape k p) (c : ℝ) : Shape k (c • p) := by
  obtain ⟨u,v,f,rfl⟩ := h
  exact ⟨_,_,by simpa only [zero_add] using (Form.const c).mul f,rfl⟩
public theorem Shape.neg (h : Shape k p) : Shape k (-p) := by simpa using h.scale (-1)
public theorem Rep.mul {a b : F} (h : Rep k a) (g : Rep j b) : Rep (k+j) (a*b) := by
  constructor
  · rw [show ReF (a*b) = ReF a * ReF b + -(ImF a * ImF b) by funext; simp only [ReF,ImF,Pi.mul_apply,Pi.add_apply,Pi.neg_apply,mul_re,sub_eq_add_neg]]
    exact (h.1.mul g.1).add (h.2.mul g.2).neg
  · rw [show ImF (a*b) = ReF a * ImF b + ImF a * ReF b by funext; simp only [ReF,ImF,Pi.mul_apply,Pi.add_apply,mul_im]]
    exact (h.1.mul g.2).add (h.2.mul g.1)

private theorem ep : Rep 1 (e 1) := by
  exact ⟨⟨_,_,Form.X,by funext; simp only [ReF,traceFn,e1,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]⟩,
    ⟨_,_,Form.Y,by funext; simp only [ImF,traceFn,e1,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]⟩⟩
private theorem en : Rep 1 (e (-1)) := by
  rw [←estar]
  exact ⟨ep.1,ep.2.neg⟩
private theorem epos (i : ℕ) : Rep i (e i) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero,e0]
    exact ⟨⟨_,_,Form.const 1,rfl⟩,⟨_,_,Form.const 0,rfl⟩⟩
  | succ i h => rw [Nat.cast_succ,←emul]; exact h.mul ep

public theorem waveRep (n : ℕ) (i : ℤ) (hl : -(n:ℤ) ≤ i) (hu : i ≤ n) : Rep (2*n) (Z i) := by
  let a := (n+i : ℤ).toNat
  let b := (n-i : ℤ).toNat
  have h : Rep b (e (-(b:ℤ))) := by
    rw [←estar]
    exact ⟨(epos b).1,(epos b).2.neg⟩
  have g := (epos a).mul h
  rw [emul,show a+b = 2*n by unfold a b; omega,
     show (a:ℤ) + -(b:ℤ) = 2*i by unfold a b; omega] at g
  exact g

end
end Cubic
