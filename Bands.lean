module
public import Waves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

@[simp] public theorem k0 : K 0 = 0 := rfl
@[simp] public theorem k1 : K 1 = 1 := rfl
@[simp] public theorem kstar (c : ℂ) : star (K c) = K (conj c) := rfl
public theorem kmul (c d : ℂ) : K c * K d = K (c*d) := rfl
public theorem kadd (c d : ℂ) : K c + K d = K (c+d) := rfl
public theorem ksub (c d : ℂ) : K c - K d = K (c-d) := rfl
public theorem kn (c : ℂ) : -K c = K (-c) := rfl
public theorem mk (M : Mean) (c : ℂ) (p : F) : M (K c*p) = c*M p := M.map_smul c p
public theorem mkr (M : Mean) (p : F) (c : ℂ) : M (p*K c) = c*M p := by rw [mul_comm,mk]
public theorem zcancel (i : ℤ) : Z i * Z (-i) = 1 := by rw [zmul,add_neg_cancel,z0]
public theorem zc (i : ℤ) : Z i * star (Z i) = 1 := by rw [zstar,zcancel]
public theorem zinv (i : ℤ) (x : ℝ) : Z i x * conj (Z i x) = 1 := congrFun (zc i) x

public inductive Poly (a b : ℤ) : F → Prop where
  | zero : Poly a b 0
  | mono (i : ℤ) (l : a ≤ i) (h : i ≤ b) : Poly a b (Z i)
  | add {p q} : Poly a b p → Poly a b q → Poly a b (p+q)
  | scale (c : ℂ) {p} : Poly a b p → Poly a b (K c*p)
public abbrev AP (j : ℕ) := Poly 0 (j:ℤ)
public abbrev Band (j : ℕ) := Poly (-(j:ℤ)) (j:ℤ)

variable {a b d l : ℤ} {p q : F}
public theorem Poly.up (h : Poly a b p) (e : d ≤ a) (f : b ≤ l) : Poly d l p := by
  induction h with
  | zero => exact .zero
  | mono i u v => exact .mono i (e.trans u) (v.trans f)
  | add _ _ u v => exact .add u v
  | scale c _ u => exact .scale c u

public theorem Poly.neg (h : Poly a b p) : Poly a b (-p) := by
  simpa only [←kn,k1,neg_mul,one_mul] using h.scale (-1)
public theorem Poly.sub (h : Poly a b p) (g : Poly a b q) : Poly a b (p-q) := by
  rw [sub_eq_add_neg]; exact h.add g.neg
public theorem Poly.conjP (h : Poly a b p) : Poly (-b) (-a) (star p) := by
  induction h with
  | zero => rw [star_zero]; exact .zero
  | mono i u v => rw [zstar]; exact .mono _ (by omega) (by omega)
  | add _ _ u v => rw [star_add]; exact .add u v
  | scale c _ u => rw [star_mul,kstar,mul_comm]; exact .scale _ u

public theorem Poly.mul (h : Poly a b p) (g : Poly d l q) : Poly (a+d) (b+l) (p*q) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | mono i s t =>
    induction g with
    | zero => rw [mul_zero]; exact .zero
    | mono j u v => rw [zmul]; exact .mono _ (by omega) (by omega)
    | add _ _ u v => rw [mul_add]; exact .add u v
    | scale c _ u => rw [mul_left_comm]; exact .scale c u
  | add _ _ u v => rw [add_mul]; exact .add u v
  | scale c _ u => rw [mul_assoc]; exact .scale c u

public theorem Poly.cn (c : ℂ) (ha : a ≤ 0) (hb : 0 ≤ b) : Poly a b (K c) := by
  simpa using (Poly.mono 0 ha hb).scale c
public theorem Poly.one (ha : a ≤ 0) (hb : 0 ≤ b) : Poly a b 1 := by
  simpa using Poly.mono 0 ha hb
public theorem sqBand {n : ℕ} (h : AP n p) : Band n (p * star p) :=
  (h.mul h.conjP).up (by omega) (by omega)

public theorem Poly.splitTop (h : Poly a b p) :
    ∃ c : ℂ, Poly a (b-1) (p-K c*Z b) := by
  induction h with
  | zero => exact ⟨0,by simp; exact .zero⟩
  | mono j s t =>
    by_cases hj : j = b
    · exact ⟨1,by simp [hj]; exact .zero⟩
    exact ⟨0,by simp; exact .mono _ s (by omega)⟩
  | add _ _ u v =>
    obtain ⟨c,hc⟩ := u
    obtain ⟨d,hd⟩ := v
    refine ⟨c+d,?_⟩
    rw [←kadd,add_mul,add_sub_add_comm]; exact hc.add hd
  | scale c _ u =>
    obtain ⟨d,hd⟩ := u
    exact ⟨c*d,by rw [←kmul,mul_assoc,←mul_sub]; exact hd.scale _⟩

public theorem Poly.empty (h : Poly a b p) (hab : b < a) : p = 0 := by
  induction h with
  | zero => rfl
  | mono j s t => omega
  | add _ _ u v => simp [u,v]
  | scale _ _ u => simp [u]

public theorem Poly.indep (h : Poly a b p) (hi : b < l) : p ≠ Z l := by
  obtain ⟨G,g⟩ := prescribe (fun i => if i = l then 1 else 0)
  have f : G p = 0 := by
    induction h with
    | zero => exact map_zero G
    | mono i u v => rw [g,if_neg (by omega)]
    | add _ _ u v => rw [map_add,u,v,add_zero]
    | scale _ _ u => rw [mk,u,mul_zero]
  intro eq; simp [eq,g] at f

end
end Cubic
