module

public import Flow

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real Balanced Finset
open scoped ComplexConjugate
noncomputable section
namespace Pulse
variable {m : ℕ} {g : Geometry (Fin m)} {r C c T ε : ℝ} {a b : ℕ → ℂ}
def charge (g : Geometry (Fin m)) (C c T ε s : ℝ) :=
  ((1/ε)*toll C c T) * H g s
theorem charges (P : Packet g r C c T ε a) :
    Integrable (charge g C c T ε) Balanced.arc ∧
    (∫ s, charge g C c T ε s ∂Balanced.arc) ≤ (1/ε)*toll C c T*(m*2) := by
  obtain ⟨intH,leH⟩ := total_mass g.circ
  refine ⟨intH.const_mul _,?_⟩
  rw [Fintype.card_fin] at leH
  unfold charge;rw [integral_const_mul]
  have pc := P.pc
  have pC := P.pC
  have pe := P.ep
  exact mul_le_mul_of_nonneg_left leH (by unfold toll;positivity)

theorem inside (P : Packet g r C c T ε a) (s : ℝ) : ‖P.z s‖ < 1 := by
  apply lt_of_le_of_lt (P.decay s)
  rw [Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos P.ep (posD g _))
theorem depth (P : Packet g r C c T ε a) (s : ℝ) :
    ‖P.z s‖*(ε*g.D s) ≤ 1-‖P.z s‖ := by
  have pc := P.ep
  have pd := posD g s
  have k := P.decay s
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)] at k
  nlinarith only [k,mul_le_mul_of_nonneg_left (add_one_le_exp (ε*g.D s)) (norm_nonneg (P.z s))]
theorem localCharge (P : Packet g r C c T ε a) (s : ℝ) :
    ‖P.V s‖*(‖P.z s‖/(1-‖P.z s‖)) ≤ charge g C c T ε s := by
  have pc := P.ep
  have pd := posD g s
  have h : ‖P.z s‖/(1-‖P.z s‖) ≤ 1/(ε*g.D s) :=
    (div_le_div_iff₀ (sub_pos.mpr (inside P s)) (by positivity)).mpr (by rw [one_mul]; exact depth P s)
  apply (mul_le_mul (P.amp s) h (div_nonneg (norm_nonneg _) (sub_pos.mpr (inside P s)).le)
    ((norm_nonneg _).trans (P.amp s))).trans
  unfold charge
  rw [mul_assoc (1/ε)]
  convert mul_le_mul_of_nonneg_left (localCost g P.pC P.pc P.pt P.floor s)
    (show 0 ≤ 1/ε by positivity) using 1
  ring

def source (P : Packet g r C c T ε a)
    (eq : ∀ k : ℕ, a k = ∫ s, P.V s*P.z s^(k+1) ∂Balanced.arc) : Source Balanced.arc a where
  z := P.z
  v := P.V
  inside := inside P
  terms := P.hi
  moment := eq
  finite := by
    let u := fun (k : ℕ) (s : ℝ) => ‖P.V s*P.z s^(k+1)‖
    have fi (k) : Integrable (u k) Balanced.arc := (P.hi k).norm
    have cmp (s) (F : Finset ℕ) : ∑ k ∈ F, u k s ≤ charge g C c T ε s := by
      have gs : HasSum (fun k : ℕ => u k s) (‖P.V s‖*(‖P.z s‖/(1-‖P.z s‖))) := by
        simpa only [u,norm_mul,norm_pow,pow_succ,div_eq_mul_inv,mul_comm (‖P.z s‖) ((1-‖P.z s‖)⁻¹)] using
          (((hasSum_geometric_of_lt_one (norm_nonneg _) (inside P s)).mul_right ‖P.z s‖).mul_left ‖P.V s‖)
      apply (gs.summable.sum_le_tsum F (fun _ _ => norm_nonneg _)).trans
      rw [gs.tsum_eq]; exact localCharge P s
    exact (sum_from_integrals (fun k => integral_nonneg (fun _ => norm_nonneg _))
      fi (charges P).1 (fun _ => le_rfl) cmp).1
end Pulse
