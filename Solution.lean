module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# An exact divisibility criterion for rational logarithmic derivatives

The two-factor equation is the algebraic obstruction in a weighted planar
Lyapunov problem. This file concerns formal polynomial derivatives only.
The dynamical reduction and the degree bounds in NOTE.md are informal.
-/

open Polynomial
namespace LyapunovDegree
variable {K : Type*} [Field K]

private theorem weighted (a : K) (U : K[X]) (n : ℕ) :
    (X-C a)*derivative ((X-C a)^n*U) =
    (X-C a)^n * (C (n : K)*U+(X-C a)*derivative U) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, Nat.succ_sub_one, pow_succ]
    ring

private theorem factor (a : K) (B D U V : K[X]) (n m : ℕ)
    (hu : U.eval a ≠ 0) (hv : V.eval a ≠ 0)
    (h : (X-C a)*B*(derivative ((X-C a)^n*U)*((X-C a)^m*V) -
        ((X-C a)^n*U)*derivative ((X-C a)^m*V)) =
        D*((X-C a)^n*U)*((X-C a)^m*V)) :
    ((n : K) - (m : K))*B.eval a = D.eval a := by
  have hh : B*((C (n : K)*U+(X-C a)*derivative U)*V -
      U*(C (m : K)*V+(X-C a)*derivative V)) = D*U*V := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (X_sub_C_ne_zero a))
      (pow_ne_zero m (X_sub_C_ne_zero a)))
    calc
      _ = B*(((X-C a)*derivative ((X-C a)^n*U))*((X-C a)^m*V) -
        ((X-C a)^n*U)*((X-C a)*derivative ((X-C a)^m*V))) := by
          rw [weighted, weighted]
          ring
      _ = D*((X-C a)^n*U)*((X-C a)^m*V) := by rw [← h]; ring
      _ = _ := by ring
  have hh' := congrArg (Polynomial.eval a) hh
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, zero_mul, add_zero] at hh'
  apply mul_right_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = B.eval a * (↑n * U.eval a * V.eval a - U.eval a * (↑m * V.eval a)) := by ring
    _ = _ := by rw [hh']; ring

/-- Clearing a simple linear factor in a logarithmic derivative recovers the
difference of root multiplicities. This identity remains valid when B vanishes
at a, although only a nonzero B(a) determines the multiplicity difference. -/
public theorem residue (a : K) (B D P Q : K[X]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : (X-C a)*B*(derivative P*Q-P*derivative Q) = D*P*Q) :
    ((P.rootMultiplicity a : K) - (Q.rootMultiplicity a : K))*B.eval a = D.eval a := by
  apply factor a B D _ _ (P.rootMultiplicity a) (Q.rootMultiplicity a)
    (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)
    (eval_divByMonic_pow_rootMultiplicity_ne_zero a hq)
  rw [P.pow_mul_divByMonic_rootMultiplicity_eq, Q.pow_mul_divByMonic_rootMultiplicity_eq]
  exact h

private theorem forced [CharZero K] (a : K) (A B P Q : K[X])
    (T n i j : ℕ) (ha : A.eval a = 0) (hda : (derivative A).eval a ≠ 0)
    (hb : B.eval a ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : C (T : K)*A*B*(derivative P*Q-P*derivative Q) =
       (C (n : K)*(C (i : K)*derivative A*B + C (j : K)*A*derivative B))*P*Q) :
    T ∣ n*i := by
  obtain ⟨U,hu⟩ := (dvd_iff_isRoot.mpr (show IsRoot A a from ha))
  have hd : (derivative A).eval a = U.eval a := by
    rw [hu, derivative_mul, derivative_X_sub_C]
    simp
  have he := residue a (C (T : K)*U*B)
    (C (n : K)*(C (i : K)*derivative A*B + C (j : K)*A*derivative B)) P Q hp hq
    (by rw [← h, hu]; ring)
  simp only [eval_mul, eval_C, eval_add, ha, mul_zero, zero_mul, add_zero, ← hd] at he
  have eq : (↑n : K)*↑i = ↑T*((P.rootMultiplicity a : K) - (Q.rootMultiplicity a : K)) := by
    apply mul_right_cancel₀ (mul_ne_zero hda hb)
    calc
      _ = ↑n * (↑i * (derivative A).eval a * B.eval a) := by ring
      _ = _ := by rw [← he]; ring
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(P.rootMultiplicity a : ℤ) - (Q.rootMultiplicity a : ℤ), ?_⟩
  apply Int.cast_injective (α := K)
  push_cast
  exact eq

private theorem power_rule (A : K[X]) (k : ℕ) :
    A*derivative (A^k) = C (k : K)*derivative A*A^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.succ_sub_one, pow_succ]
    ring

/-- Each factor has a simple root away from the zero set of the other.
For coprime natural weights i and j, the displayed equation admits a nonzero
rational solution P/Q exactly when T divides n. There is no assumption that
the chosen representation P/Q is reduced. -/
public theorem two_factor [CharZero K] (A B : K[X]) (a b : K) (T n i j : ℕ)
    (cop : Nat.Coprime i j)
    (ha : A.eval a = 0) (hda : (derivative A).eval a ≠ 0) (hba : B.eval a ≠ 0)
    (hb : B.eval b = 0) (hdb : (derivative B).eval b ≠ 0) (hab : A.eval b ≠ 0) :
    (∃ P Q : K[X], P ≠ 0 ∧ Q ≠ 0 ∧
       C (T : K)*A*B*(derivative P*Q-P*derivative Q) =
       (C (n : K)*(C (i : K)*derivative A*B + C (j : K)*A*derivative B))*P*Q) ↔
       T ∣ n := by
  constructor
  · rintro ⟨P,Q,hp,hq,h⟩
    have hi := forced a A B P Q T n i j ha hda hba hp hq h
    have hj := forced b B A P Q T n j i hb hdb hab hp hq (by
      calc
        _ = C (T : K)*A*B*(derivative P*Q-P*derivative Q) := by ring
        _ = _ := by rw [h]; ring)
    have hd := Nat.dvd_gcd hi hj
    rw [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one] at hd
    exact hd
  · rintro ⟨k,rfl⟩
    have hA : A ≠ 0 := by intro h; simp [h] at hab
    have hB : B ≠ 0 := by intro h; simp [h] at hba
    refine ⟨A^(k*i)*B^(k*j), 1, mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB), one_ne_zero, ?_⟩
    rw [derivative_mul, derivative_one, mul_zero, sub_zero, mul_one, mul_one]
    calc
      _ = C (T : K)*((A*derivative (A^(k*i)))*B*B^(k*j) +
        A*A^(k*i)*(B*derivative (B^(k*j)))) := by ring
      _ = _ := by
        rw [power_rule, power_rule]
        simp only [Nat.cast_mul, map_mul]
        ring
end LyapunovDegree
