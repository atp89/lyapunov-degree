module

public import Upper
public import SpeedProfile

@[expose] public section

open Collision Real Metric Finset Balanced MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
variable {m : ℕ}
def amp (m : ℕ) (C ε c : ℝ) :=
  Geometry.prefactor (2*m+2) (3*Balanced.L^(m+2)*3^(2*m+2)*C) ε c 0 * (m*2)
def project (B : ℂ → ℂ) (i : ℕ) := conj (Balanced.coef B (i+1)) / ((2*π:ℝ):ℂ)
theorem projection_cost {r A : ℝ} (pr : 0 < r) (B : ℂ → ℂ)
    (h : Summable (fun k : ℕ => (1+r*k)*‖Balanced.coef B k‖))
    (le : ∑' k : ℕ, (1+r*k)*‖Balanced.coef B k‖ ≤ A) :
    Tail.Good r (project B) ∧ Tail.data r (project B) ≤ A := by
  let c := fun k : ℕ => (1+r*k)*‖Balanced.coef B k‖
  let f := fun i : ℕ => i+1
  have inj : Function.Injective f := fun _ _ e => Nat.add_right_cancel e
  have cmp (i : ℕ) : Tail.w r i*‖project B i‖ ≤ c (f i) := by
    unfold c f project Tail.w
    have pi := Real.sin_le (x:=π/2) (by positivity)
    rw [Real.sin_pi_div_two] at pi
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos turn,Complex.norm_conj,
      Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by linarith)) (by positivity)
  have w := Summable.of_nonneg_of_le (fun i => mul_nonneg (Tail.wp pr i).le (norm_nonneg _))
    cmp (h.comp_injective inj)
  exact ⟨w,(w.tsum_le_tsum_of_inj f inj (fun k _ => by unfold c;positivity) cmp h).trans le⟩
structure Chart (g : Geometry (Fin m)) (ε c T : ℝ) where
  x : ℝ → Fin m → ℝ
  tangent : ℝ → ℂ
  V : ℝ → ℝ → ℂ
  U : ℝ → ℝ → ℂ
  small : ∀ k, g.r k ≤ 1
  mass : ∀ k, T ≤ g.mass k
  bound : ∀ t k, |x t k| ≤ π
  dist : ∀ t k, g.d t k = g.r k + |x t k|
  per : g.curve ε (2*π) = g.curve ε 0 + ((2*π:ℝ):ℂ)
  co : Continuous (g.curve ε)
  tan : ∀ t ∈ Ioo 0 (2*π), HasDerivWithinAt (g.curve ε) (tangent t) (Ioi t) t
  unit : ∀ t, ‖V t 0‖ = 1
  ode : ∀ t, ∀ y ∈ Icc 0 (ε*g.D t), HasDerivAt (V t) (-U t y*V t y) y
  sp : ∀ t, ∀ y ∈ Icc 0 (ε*g.D t), 2*c*g.Y t ≤ (U t y).re*(ε*g.D t)
variable {g : Geometry (Fin m)} {ε c T C : ℝ}
def Piece (D : Chart g ε c T) (C : ℝ) (i : Fin m) (B : ℂ → ℂ) : Prop :=
  Function.Periodic B ((2*π:ℝ):ℂ) ∧
  (∀ t : ℝ, ∃ r : ℝ, ‖g.curve ε t - t‖ < r ∧ DifferentiableOn ℂ B (ball (t:ℂ) r)) ∧
  ∃ M : ℝ → ℂ, (∀ t, ‖M t‖ ≤ C) ∧
    let H := fun t => M t * D.V t (ε*g.D t)
    (∀ t, B (g.curve ε t)*D.tangent t = g.block (2*m+2) (m+2) D.x ε H i t) ∧
    (∀ k : ℕ, Integrable (fun t => g.block (2*m+2) (m+2) D.x ε H i t * g.wave ε t^k) Balanced.arc)
def Resolved (m : ℕ) (ε : ℝ) : Prop :=
  ∀ (B : Funds m) (C T : ℝ), 0 ≤ C → amp m C ε B.γ ≤ B.A → B.K ≤ T →
    ∀ (g : Geometry (Fin m)) (D : Chart g ε B.γ T) (i : Fin m) (b : ℂ → ℂ),
    Piece D C i b →
    Tail.Good (g.r i) (project b) ∧ Tail.data (g.r i) (project b) ≤ B.η T (g.mass i)
theorem resolve (m : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → Resolved m ε := by
  obtain ⟨e,pe,f⟩ := uniform_fourier m
  refine ⟨e,pe,?_⟩
  intro ε pos sm B C T pc cost ht g D i b spec
  obtain ⟨per,an,M,cap,eq,hi⟩ := spec
  obtain ⟨s,h⟩ := f g ε C B.γ T D.x i b D.tangent M D.V D.U pos sm pc B.gp
    (B.kp.trans ht) D.small D.mass D.bound D.dist per D.per D.co D.tan an D.unit D.ode D.sp cap eq hi
  apply projection_cost (g.circ i).pos b s
  apply h.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg (g.mass_pos i).le _)
  have u := mul_le_mul_of_nonneg_right cost (exp_pos (-(B.γ*T))).le
  unfold amp Geometry.prefactor Balanced.constant at u
  unfold Geometry.prefactor Balanced.constant
  rw [mul_zero,neg_zero,exp_zero] at u
  linarith only [u]
end DegreeLaw
