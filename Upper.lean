module

public import Funds

@[expose] public section

open Collision Real Metric Finset
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {n : ℕ} {G : ℝ → ℝ} {d : ℝ} {B : Funds m}
structure Corrector (G : ℝ → ℝ) (n : ℕ) (d : ℝ) (B : Funds m) (T : ℝ)
    (r μ : Fin m → ℝ) (a : Fin m → ℕ → ℂ) (b : Fin m → Fin m → ℕ → ℂ) where
  cost : ℝ
  price : cost ≤ B.M*B.spend T
  Q : ℝ → ℝ
  V : ℝ → ℝ
  v : ℝ → ℂ
  R : ℝ → ℂ
  W : Fin m → ℝ → ℂ
  χ : Fin m → ℝ → ℂ
  unit : ∀ t, ‖v t‖ = 1
  pos : ∀ t, 0 < Q t
  derivQ : ∀ t, HasDerivAt Q (2*(cost-n*d-V t-n*G t)*Q t) t
  factor : ∀ t, R t * v t = diskArg t ^ n * Q t
  analytic : AnalyticTrace R
  pu : ∀ t, ∑ i, χ i t = 1
  split : Tail.Split v W χ a b
  dv : Differentiable ℝ v
  dw : ∀ i, Differentiable ℝ (W i)
  cap : ∀ i t, ‖W i t‖ ≤ 1
  shape : Fin m → ℝ → ℝ
  nn : ∀ i t, 0 ≤ shape i t
  major : ∀ i t, Tail.rate v (W i) (r i) t ≤ B.H*μ i*shape i t
  supply : ∀ t, ∑ i, B.l*B.spend T*shape i t ≤ V t
variable {T : ℝ} {r μ : Fin m → ℝ} {a : Fin m → ℕ → ℂ} {b : Fin m → Fin m → ℕ → ℂ}
def Corrector.toBlocks (u : Corrector G n d B T r μ a b) (many : 0 < m)
    (ht : B.K ≤ T) (hm : ∀ i, T ≤ μ i) (R : Tail.Rows r (fun i => B.η T (μ i)) a b) :
    Blocks G n d u.cost (fun _ : Fin m => E) where
  a := u.Q
  V := u.V
  v := u.v
  R := u.R
  χ := u.χ
  e := fun i x t => u.W i t * Tail.eval (r i) x t
  F := R.next
  η := fun i => B.η T (μ i)
  m := m
  pm := by exact_mod_cast many
  small := fun i => (B.small_one ht (hm i)).trans (by norm_num)
  seed := R.seed
  lip := R.lip
  pos := u.pos
  vn := by
    intro t
    apply le_trans _ (u.supply t)
    apply sum_nonneg;intro i _
    exact mul_nonneg (mul_pos B.lp (mul_pos B.pos (exp_pos _))).le (u.nn i t)
  der := u.derivQ
  unit := u.unit
  factor := u.factor
  an := u.analytic
  pu := u.pu
  res := Tail.cancel R u.split
  size := fun i x t => Tail.part_bound (R.pr i) _ _ (u.unit t) (u.cap i t) x t
  budget := B.total μ many ht hm
  rate := fun i => Tail.rate u.v (u.W i) (r i)
  rp := fun i t => by have := R.pr i;unfold Tail.rate;positivity
  smooth := fun i x t => (Tail.partD (R.pr i) u.v (u.W i) u.dv (u.dw i) u.unit x t).1
  speed := fun i x t => (Tail.partD (R.pr i) u.v (u.W i) u.dv (u.dw i) u.unit x t).2
  pay := fun t => (sum_le_sum (fun i _ =>
    B.settle ht (hm i) (u.nn i t) (u.major i t))).trans (u.supply t)
variable {p M w e L : ℝ} (P : Profile m p M)
def Inputs (G : ℝ → ℝ) (d : ℝ) (B : Funds m) (n : ℕ) : Prop :=
  ∃ (T : ℝ) (r μ : Fin m → ℝ) (a : Fin m → ℕ → ℂ) (b : Fin m → Fin m → ℕ → ℂ),
    B.K ≤ T ∧ n*P.rho ≤ T ∧ (∀ i, T ≤ μ i) ∧
    Tail.Rows r (fun i => B.η T (μ i)) a b ∧ Nonempty (Corrector G n d B T r μ a b)
theorem block_family (c : Constants m p M e L) (B : Funds m) {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → Inputs P G d B n) :
    blockFamily G P.sigma d (B.upper L M) N := by
  intro n hn
  obtain ⟨T,r,μ,a,b,ht,ge,hm,R,⟨u⟩⟩ := h n hn
  exact ⟨u.cost,u.price.trans (B.price P c n T ge), Fin m,inferInstance,
    fun _ => E, inferInstance,fun _ => inferInstance,⟨u.toBlocks P.many ht hm R⟩⟩
end DegreeLaw
