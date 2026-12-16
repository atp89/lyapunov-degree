module

public import Reach

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real Balanced
open scoped ComplexConjugate
noncomputable section
namespace Pulse
variable {m : ℕ} {g : Geometry (Fin m)} {r C c T ε : ℝ} {a b : ℕ → ℂ}
def Aligned (P : Packet g r C c T ε a) : Prop :=
  (∀ k : ℕ, a k = ∫ s, P.V s*P.z s^(k+1) ∂Balanced.arc) ∧
  ∀ s, P.z s = (‖P.z s‖:ℂ)*circle s
theorem bn (P : Packet g r C c T ε a) : 0 ≤ budget m C c T ε := by
  have := P.ep
  have := P.pc
  have := P.pC
  unfold budget fee toll; positivity
theorem localSlope (P : Packet g r C c T ε a) (Q : Packet g r C c T ε b)
    (pa : Aligned P) (pb : Aligned Q)
    (small : budget m C c T ε ≤ 1/8)
    (R : Rows (R0 r) (J (budget m C c T ε)) (U0 a) (U1 b))
    (x : Fin 1 → DegreeLaw.E) (fx : R.next x=x)
    (bd : ∀ i, ‖x i‖ ≤ 2*budget m C c T ε) (t : ℝ) :
    ‖deriv (eval r (x 0)) t‖ ≤ 2*budget m C c T ε/g.D (2*t) := by
  obtain ⟨ci,cm⟩ := charges P
  have pl := slot_pos g P.ep t
  have h := fixedSlope (source P pa.1) (source Q pb.1) ci (localCharge P) (localCharge Q)
    t pl.le (reach P pa.2 t) (reach Q pb.2 t) R x fx
  apply le_of_mul_le_mul_left _ pl
  apply h.trans
  have pe := P.ep
  have pc := P.pc
  have pC := P.pC
  have pd := posD g (2*t)
  have f : 1+‖x 0‖ ≤ 5/4 := by linarith [bd 0]
  have v := mul_le_mul cm f (by positivity) (show 0 ≤ (1/ε)*toll C c T*(m*2) by unfold toll;positivity)
  apply (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)).trans
  have e : 2+π*ε ≤ 6 := by nlinarith only [mul_le_mul pi_le_four P.es pe.le (by norm_num : (0:ℝ) ≤ 4)]
  have ln : 0 ≤ toll C c T := by unfold toll;positivity
  unfold slot budget fee
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ toll C c T*m by positivity),
    show 0 ≤ toll C c T*m by positivity]

theorem uniform (P : Packet g r C c T ε a) (Q : Packet g r C c T ε b)
    (pa : Aligned P) (pb : Aligned Q)
    (small : budget m C c T ε ≤ 1/8) :
    ∃ R : Rows (R0 r) (J (budget m C c T ε)) (U0 a) (U1 b),
    ∃ x, R.next x=x ∧ (∀ y, R.next y=y → y=x) ∧ ∀ t,
      ‖eval r (x 0) t‖ + g.D (2*t) * ‖deriv (eval r (x 0)) t‖ ≤ 4*budget m C c T ε := by
  have h : fee C c T ε*(Fintype.card (Fin m)*2) ≤ 1/2 := by
    rw [Fintype.card_fin];exact small.trans (by norm_num)
  have s := scalar_fixed g P Q h
  rw [Fintype.card_fin] at s
  obtain ⟨R,x,fx,bd,un⟩ := s
  refine ⟨R,x,fx,un,fun t => ?_⟩
  have k := (le_div_iff₀ (posD g _)).mp (localSlope P Q pa pb small R x fx bd t)
  have l : ‖eval r (x 0) t‖ ≤ 2*budget m C c T ε := (evalD P.pr _ t).1.trans (bd 0)
  linarith only [k,l]
end Pulse
