module

public import Cancellation

@[expose] public section

open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Collision
variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, CompleteSpace (E i)]

/-- Data before solving the simultaneous projection equations.
The scalar V includes the half-degree n. The budgets are in the ray angle. -/
structure Blocks (G : ℝ → ℝ) (n : ℕ) (d cost : ℝ) (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] where
  a : ℝ → ℝ
  V : ℝ → ℝ
  v : ℝ → ℂ
  R : ℝ → ℂ
  χ : ι → ℝ → ℂ
  e : ∀ i, E i → ℝ → ℂ
  F : (∀ i, E i) → (∀ i, E i)
  η : ι → ℝ
  m : ℝ
  pm : 0 < m
  small : ∀ i, m*η i ≤ 1/2
  seed : ∀ i, ‖F 0 i‖ ≤ η i
  lip : ∀ x y i, ‖F x i - F y i‖ ≤ η i * (m*‖x-y‖)
  pos : ∀ t, 0 < a t
  vn : ∀ t, 0 ≤ V t
  der : ∀ t, HasDerivAt a (2*(cost-n*d-V t-n*G t)*a t) t
  unit : ∀ t, ‖v t‖ = 1
  factor : ∀ t, R t * v t = diskArg t ^ n * a t
  an : AnalyticTrace R
  pu : ∀ t, ∑ i, χ i t = 1
  res : ∀ (x : ∀ i, E i) i, AnalyticTrace (fun t =>
    χ i t * (v t + v t^2 * conj (∑ j, e j (x j) t)) + e i (F x i) t)
  size : ∀ i x t, |part (v t) (e i x t)| ≤ 2*‖x‖
  budget : ∑ i, 4*η i ≤ 1/2
  rate : ι → ℝ → ℝ
  rp : ∀ i t, 0 ≤ rate i t
  smooth : ∀ i x, Differentiable ℝ (fun t => part (v t) (e i x t))
  speed : ∀ i x t, deriv (fun s => part (v s) (e i x s)) t ≤ ‖x‖ * rate i t
  pay : ∀ t, ∑ i, 2*η i * rate i t ≤ V t

theorem construct {G : ℝ → ℝ} {n : ℕ} {d cost : ℝ}
    (b : Blocks G n d cost E) (hd : cost < n*d) : Hom G (2*n) true := by
  obtain ⟨x,eq,bound,_⟩ := solve b.F b.η b.m b.pm b.small b.seed b.lip
  let e := fun i => b.e i (x i)
  let u := fun i t => part (b.v t) (e i t)
  let q := correction b.v e
  have pq (t) : 1/2 ≤ q t := by
    have r : |∑ i, u i t| ≤ 1/2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ b.budget
      apply sum_le_sum
      intro i _
      exact (b.size i (x i) t).trans (by linarith only [bound i])
    change 1/2 ≤ 1 + ∑ i, u i t
    linarith [(abs_le.mp r).1]
  have sl : Slice (2*n) (fun t => b.a t * q t) := by
    apply cancellation b.unit b.factor b.an b.pu
    intro i
    have res := b.res x i
    rw [eq] at res
    exact res
  refine ⟨_,sl,fun t => mul_pos (b.pos t) (by linarith [pq t]),?_⟩
  intro t
  let z := ∑ i, deriv (u i) t
  have dq : HasDerivAt q z t := by
    exact (HasDerivAt.fun_sum (u:=univ) (A:=u) (A':=fun i => deriv (u i) t)
      (fun i _ => (b.smooth i (x i) t).hasDerivAt)).const_add 1
  have le : z ≤ b.V t := by
    apply le_trans _ (b.pay t)
    apply sum_le_sum
    intro i _
    exact (b.speed i (x i) t).trans (mul_le_mul_of_nonneg_right (bound i) (b.rp i t))
  have p := b.pos t
  have qpos : 0 < q t := by linarith [pq t]
  have under : z ≤ 2*b.V t*q t := by nlinarith [b.vn t,pq t]
  change ((2*n:ℕ):ℝ)*G t*(b.a t*q t) + deriv (b.a * q) t < 0
  rw [((b.der t).mul dq).deriv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left under p.le,mul_pos (sub_pos.mpr hd) (mul_pos p qpos)]
end Collision
