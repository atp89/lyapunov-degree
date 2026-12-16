module

public import PhaseFlow

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e a C K T : ℝ} {V U W R : ℂ → ℂ}
def small (g : Geometry (Fin m)) (e : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ s z, z ∈ region g e s → ‖W z-W s‖ ≤ ‖W s‖/2
structure Window (g : Geometry (Fin m)) (e K C : ℝ) (W R : ℂ → ℂ) : Prop where
  wk : 1 ≤ K
  pc : 0 < C
  lo : ∀ s : ℝ, weight g K s ≤ C*‖W s‖
  first : Local g e W
  second : Local g e R
  changeW : small g e W
  changeR : small g e R
  mirror : ∀ s : ℝ, ‖R s‖ = ‖W s‖
structure Limits (g : Geometry (Fin m)) (e K T r : ℝ) : Prop where
  pe : 0 < e
  se : e ≤ 1
  cap : ∀ s, e*g.D s ≤ 1
  kt : K ≤ T
  floor : ∀ i, T ≤ g.mass i
  pr : 0 < r
  tiny : ∀ s, r ≤ g.D s
variable {r : ℝ}
theorem nearby (J : Limits g e K T r) (s : ℝ) : path g e s ∈ region g e s := by
  rw [region,mem_ball,dist_eq_norm]
  exact (jump g e J.pe s).trans_lt (by nlinarith [mul_pos J.pe (posD g s)])
theorem inverse (L : Window g e K C W R) (J : Limits g e K T r)
    {s : ℝ} {z : ℂ} (h : z ∈ region g e s) :
    1 ≤ 2*C*g.Y s^2*‖W z‖ ∧ ‖R z‖ ≤ 3*‖W z‖ := by
  have cmp := L.changeW s z h
  have low : ‖W s‖ ≤ 2*‖W z‖ := by linarith [norm_sub_norm_le (W s) (W z),norm_sub_rev (W s) (W z)]
  have up : ‖R z‖ ≤ 3*‖W z‖ := by
    have d := L.changeR s z h;rw [L.mirror s] at d
    linarith [norm_sub_norm_le (R z) (R s),L.mirror s]
  refine ⟨?_,up⟩
  have p := L.pc
  have w := sandwich g (zero_lt_one.trans_le L.wk) J.kt J.floor s
  have l := (L.lo s).trans (mul_le_mul_of_nonneg_left low p.le)
  have f : (g.Y s / K)^2 ≤ g.Y s^2 :=
    pow_le_pow_left₀ (div_nonneg (posY g s).le (zero_le_one.trans L.wk)) (div_le_self (posY g s).le L.wk) 2
  exact w.2.2.1.trans ((mul_le_mul l f (sq_nonneg _) (by positivity)).trans_eq (by ring))
theorem safe (L : Window g e K C W R) (J : Limits g e K T r)
    {s : ℝ} {z : ℂ} (h : z ∈ region g e s) : W z ≠ 0 := by
  have v := (inverse L J h).1
  intro t;rw [t,norm_zero,mul_zero] at v;norm_num at v
def symA (V W : ℂ → ℂ) (z : ℂ) := V z/W z
def symB (V W R : ℂ → ℂ) (z : ℂ) := V z^2*R z/W z
theorem localA (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r) :
    Local g e (symA V W) :=
  ⟨fun z => by unfold symA;rw [P.per z,L.first.1 z],
   fun s => ((phaseLocal P).2 s).div (L.first.2 s) (fun _ hz => safe L J hz)⟩
theorem localB (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r) :
    Local g e (symB V W R) :=
  ⟨fun z => by unfold symB;rw [P.per z,L.first.1 z,L.second.1 z],
   fun s => ((((phaseLocal P).2 s).pow 2).mul (L.second.2 s)).div (L.first.2 s) (fun _ hz => safe L J hz)⟩
def cost (C : ℝ) := 2*(2*C+3)
theorem amplitudes (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (s : ℝ) (F : ℂ → ℂ) (choice : F=symA V W ∨ F=symB V W R) :
    ‖density g e F s‖ ≤ cost C*g.Y s^2*exp (-(2*rate m e a*g.Y s)) := by
  let z := path g e s
  have wz : 0 < ‖W z‖ := norm_pos_iff.mpr (safe L J (nearby J s))
  obtain ⟨low,up⟩ := inverse L J (nearby J s)
  have pc := L.pc
  have h : 1 ≤ g.Y s := (L.wk.trans J.kt).trans (above g s J.floor)
  have p : 0 < rate m e a := div_pos (mul_pos P.pa (thinPos g P.pe)) (by norm_num)
  have v : ‖V z‖ ≤ 1 := (decay P s).trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by positivity) (posY g s).le)))
  have cmp : ‖F z‖ ≤ (2*C+3)*g.Y s^2*‖V z‖ := by
    rcases choice with rfl|rfl
    · rw [symA,norm_div,div_le_iff₀ wz]
      have l : 1 ≤ (2*C+3)*g.Y s^2*‖W z‖ :=
        low.trans (by gcongr;linarith)
      linarith only [mul_le_mul_of_nonneg_left l (norm_nonneg (V z))]
    · rw [symB,norm_div,norm_mul,norm_pow,div_le_iff₀ wz]
      have l : 3 ≤ (2*C+3)*g.Y s^2 := by
        nlinarith only [pc,h,sq_nonneg (g.Y s-1),mul_nonneg pc.le (sq_nonneg (g.Y s))]
      have j : ‖V z‖^2 ≤ ‖V z‖ := by nlinarith [norm_nonneg (V z)]
      have q := mul_le_mul j up (norm_nonneg (R z)) (norm_nonneg (V z))
      linarith only [q,mul_le_mul_of_nonneg_right l (mul_nonneg (norm_nonneg (V z)) wz.le)]
  rw [density,norm_mul,norm_mul]
  have nc : ‖normal‖ ≤ 1 := by
    rw [normal,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.sin_le (show (0:ℝ) ≤ π/2 by positivity), Real.sin_pi_div_two])
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) nc) (norm_nonneg _)).trans
  apply (mul_le_mul cmp (tanB g e J.pe J.se s) (norm_nonneg _) (by positivity)).trans
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (decay P s)
    (show 0 ≤ 2*(2*C+3)*g.Y s^2 by positivity)]
end Soft
