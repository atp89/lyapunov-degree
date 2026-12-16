module

public import Sharp
public import TailCancel

@[expose] public section

open Balanced Real Finset MeasureTheory DegreeLaw DegreeLaw.Tail
noncomputable section
namespace OneWindow
variable {ι : Type} [Fintype ι] (g : Geometry ι)

def toll (C c T : ℝ) := C*(3/c)^3*exp (-(c*T))
theorem localCost {C c T : ℝ} (pC : 0 ≤ C) (pc : 0 < c) (pt : 1 ≤ T)
    (floor : ∀ i, T ≤ g.mass i) (t : ℝ) :
    C*g.Y t^2*exp (-(2*c*g.Y t))*(1/g.D t) ≤ toll C c T * H g t := by
  have y := posY g t
  have d := posD g t
  have v := pt.trans (above g t floor)
  have bd : g.D t ≤ g.Y t*g.r (g.j t) :=
    (le_mul_of_one_le_left d.le pt).trans (incline g t floor)
  have h : 1/g.D t ≤ g.Y t*H g t :=
    density_control (fun i => (g.circ i).pos)
      (fun i => (g.circ i).pos.trans_le ((g.circ i).le t)) bd
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*g.Y t^2*exp (-(2*c*g.Y t)))).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (posH g t).le
  have b : g.Y t^3 ≤ (3/c)^3*exp (c*g.Y t) := by
    have w0 := absorb_power 2 y.le pc
    norm_num at w0
    exact w0
  calc
    _ = C*(g.Y t)^3 * exp (-(2*c*g.Y t)) := by ring
    _ ≤ C*((3/c)^3*exp (c*g.Y t))*exp (-(2*c*g.Y t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pC) (by positivity)
    _ ≤ toll C c T := by
      unfold toll
      rw [←mul_assoc,mul_assoc _ (exp (c*g.Y t)),←exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left (above g t floor) pc.le]

def fee (C c T ε : ℝ) := (8/ε^2)*toll C c T
structure Packet (r C c T ε : ℝ) (a : ℕ → ℂ) where
  V : ℝ → ℂ
  z : ℝ → ℂ
  pC : 0 ≤ C
  pc : 0 < c
  pt : 1 ≤ T
  floor : ∀ i, T ≤ g.mass i
  ep : 0 < ε
  es : ε ≤ 1
  small : ∀ t, ε*g.D t ≤ 1
  pr : 0 < r
  tiny : ∀ t, r ≤ g.D t
  amp : ∀ t, ‖V t‖ ≤ C*g.Y t^2*exp (-(2*c*g.Y t))
  decay : ∀ t, ‖z t‖ ≤ exp (-(ε*g.D t))
  hi : ∀ k : ℕ, Integrable (fun t => V t * z t^(k+1)) Balanced.arc
  contour : ∀ k, ‖a k‖ ≤ ‖∫ t, V t * z t^(k+1) ∂Balanced.arc‖
variable {r C c T ε : ℝ} {a b : ℕ → ℂ}

theorem projected (P : Packet g r C c T ε a) :
    Good r a ∧ data r a ≤ fee C c T ε * (Fintype.card ι * 2) := by
  let f := fun (k : ℕ) (t : ℝ) => w r k*‖P.V t*P.z t^(k+1)‖
  have fi (k) : Integrable (f k) Balanced.arc := (P.hi k).norm.const_mul _
  have bd (k) : w r k*‖a k‖ ≤ ∫ t, f k t ∂Balanced.arc := by
    unfold f
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((P.contour k).trans (norm_integral_le_integral_norm _))
      (wp P.pr _).le
  have cmp (t) (s : Finset ℕ) : ∑ k ∈ s, f k t ≤ fee C c T ε * H g t := by
    let V := C*g.Y t^2*exp (-(2*c*g.Y t))
    let l := fun k : ℕ => k+1
    have pe := P.ep
    have pd := posD g t
    have pr := P.pr
    have vp : 0 ≤ V := (norm_nonneg _).trans (P.amp t)
    have h := finite_geometric pe P.es pd (P.small t) pr (s.image l)
    rw [sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq : Set.InjOn l (↑s : Set ℕ))] at h
    apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left h vp) _)
    · rw [mul_sum]
      apply sum_le_sum
      intro k _
      unfold f
      rw [norm_mul,norm_pow]
      have a1 := mul_le_mul (P.amp t)
        (pow_le_pow_left₀ (norm_nonneg _) (P.decay t) (k+1)) (by positivity) vp
      apply (mul_le_mul_of_nonneg_left a1 (wp P.pr k).le).trans
      unfold V w l
      push_cast
      exact le_of_eq (by ring)
    · have h1 : (1+r/g.D t)/g.D t ≤ 2/g.D t := by
        apply div_le_div_of_nonneg_right _ pd.le
        linarith [(div_le_one pd).mpr (P.tiny t)]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
         (by positivity : 0 ≤ 4/ε^2)) vp).trans
      have l1 := mul_le_mul_of_nonneg_left (localCost g P.pC P.pc P.pt P.floor t)
        (show 0 ≤ 8/ε^2 by positivity)
      unfold fee V
      convert l1 using 1 <;> ring
  obtain ⟨intH,leH⟩ := total_mass g.circ
  obtain ⟨su,sb⟩ := sum_from_integrals (fun k => mul_nonneg (wp P.pr k).le (norm_nonneg _))
    fi (intH.const_mul (fee C c T ε)) bd cmp
  refine ⟨su,sb.trans ?_⟩
  rw [integral_const_mul]
  have := P.pC
  have := P.pc
  exact mul_le_mul_of_nonneg_left leH (by unfold fee toll;positivity)

theorem scalar_fixed (P : Packet g r C c T ε a) (Q : Packet g r C c T ε b)
    (small : fee C c T ε * (Fintype.card ι * 2) ≤ 1/2) :
    ∃ R : Rows (fun _ : Fin 1 => r) (fun _ => fee C c T ε * (Fintype.card ι * 2))
      (fun _ => a) (fun _ _ => b),
    ∃ x, R.next x = x ∧ (∀ i, ‖x i‖ ≤ 2*(fee C c T ε * (Fintype.card ι * 2))) ∧
       ∀ y, R.next y = y → y=x := by
  have A := projected g P
  have B := projected g Q
  let R : Rows (fun _ : Fin 1 => r) (fun _ => fee C c T ε * (Fintype.card ι * 2))
      (fun _ => a) (fun _ _ => b) :=
    ⟨fun _ => P.pr,fun _ => A.1,fun _ _ => B.1,fun _ => A.2,fun _ _ => B.2⟩
  exact ⟨R,Collision.solve R.next _ (↑(1:ℕ)) (by norm_num)
    (fun _ => by simpa using small) R.seed R.lip⟩
end OneWindow
