module

public import SoftSymbols

@[expose] public section

open Balanced Real OneWindow MeasureTheory Metric Set Collision Pulse
noncomputable section
namespace Soft
variable {m : ℕ} {g : Geometry (Fin m)} {e a C K T r : ℝ} {V U W R : ℂ → ℂ}
def packet (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (F : ℂ → ℂ) (choice : F=symA V W ∨ F=symB V W R) :
    Packet g r (cost C) (rate m e a) T (thin m e) (coeff F) := by
  have hf : Local g e F := by
    rcases choice with rfl|rfl
    · exact localA P L J
    · exact localB P L J
  have pt := thinPos g J.pe
  have le : thin m e ≤ e := div_le_self J.pe.le (sc g)
  have := L.pc
  exact {
    V := density g e F
    z := node g e
    pC := by unfold cost;positivity
    pc := div_pos (mul_pos P.pa pt) (by norm_num)
    pt := L.wk.trans J.kt
    floor := J.floor
    ep := pt
    es := le.trans J.se
    small := fun t => (mul_le_mul_of_nonneg_right le (posD g t).le).trans (J.cap t)
    pr := J.pr
    tiny := J.tiny
    amp := fun s => amplitudes P L J s F choice
    decay := fun s => by rw [nodeNorm,exp_le_exp,neg_le_neg_iff]; exact thickness g e J.pe s
    hi := fun k => (moments g e J.pe hf k).1
    contour := fun k => le_of_eq (congrArg norm (moments g e J.pe hf k).2)
  }
theorem aligned (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (F : ℂ → ℂ) (choice : F=symA V W ∨ F=symB V W R) :
    Aligned (packet P L J F choice) := by
  have hf : Local g e F := by
    rcases choice with rfl|rfl
    · exact localA P L J
    · exact localB P L J
  refine ⟨fun k => (moments g e J.pe hf k).2,fun s => ?_⟩
  change node g e s = (‖node g e s‖:ℂ)*circle s
  rw [nodeNorm,nodeEq]
def price (m : ℕ) (C e a T : ℝ) := budget m (cost C) (rate m e a) T (thin m e)
theorem seriesBound (P : Phase g e a V U) (L : Window g e K C W R) (J : Limits g e K T r)
    (sm : price m C e a T ≤ 1/8) :
    ∃ B : DegreeLaw.Tail.Rows (R0 r) (OneWindow.J (price m C e a T))
        (U0 (coeff (symA V W))) (U1 (coeff (symB V W R))),
    ∃ x, B.next x=x ∧ (∀ y, B.next y=y → y=x) ∧ ∀ t,
      ‖DegreeLaw.Tail.eval r (x 0) t‖ + g.D (2*t) * ‖deriv (DegreeLaw.Tail.eval r (x 0)) t‖
        ≤ 4*price m C e a T :=
  Pulse.uniform (packet P L J _ (Or.inl rfl)) (packet P L J _ (Or.inr rfl))
    (aligned P L J _ (Or.inl rfl)) (aligned P L J _ (Or.inr rfl)) sm
end Soft
