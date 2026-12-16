module

public import ScalarProjection

@[expose] public section

open Real Balanced Finset MeasureTheory
noncomputable section
namespace OneWindow
variable {ι : Type} [Fintype ι] (g : Geometry ι)

/-- Lipschitz transport of the Cauchy derivative cost to the source point. -/
theorem cauchy {x d s k : ℝ} (_px : 0 < x) (pd : 0 < d) (ps : 0 ≤ s)
    (pk : 0 < k) (lip : x ≤ d+s) (z : ℂ)
    (unit : ‖z‖ ≤ 1) (chord : k*(d+s) ≤ ‖1-z‖) :
    x*‖z/(1-z)^2‖ ≤ (1/k^2)*(1/d) := by
  have pos := mul_pos pk (add_pos_of_pos_of_nonneg pd ps)
  rw [norm_div,norm_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (pos.trans_le chord))]
  have y := mul_le_mul lip unit (norm_nonneg _) (by positivity)
  have f : d*(d+s) ≤ (d+s)^2 := by nlinarith
  have q := pow_le_pow_left₀ pos.le chord 2
  field_simp
  nlinarith only [q,mul_le_mul_of_nonneg_left f (sq_nonneg k),
    mul_le_mul_of_nonneg_left y (show 0 ≤ k^2*d by positivity)]

theorem derivativeCost {C c T k x : ℝ} (pC : 0 ≤ C) (pc : 0 < c) (pt : 1 ≤ T)
    (floor : ∀ i, T ≤ g.mass i) (px : 0 < x) (pk : 0 < k)
    (z V : ℝ → ℂ) (s : ℝ → ℝ)
    (ps : ∀ t, 0 ≤ s t) (lip : ∀ t, x ≤ g.D t+s t)
    (unit : ∀ t, ‖z t‖ ≤ 1)
    (chord : ∀ t, k*(g.D t+s t) ≤ ‖1-z t‖)
    (amp : ∀ t, ‖V t‖ ≤ C*g.Y t^2*exp (-(2*c*g.Y t)))
    (hi : Integrable (fun t => V t*(z t/(1-z t)^2)) Balanced.arc) :
    x*‖∫ t, V t*(z t/(1-z t)^2) ∂Balanced.arc‖ ≤
      (1/k^2)*toll C c T*(Fintype.card ι*2) := by
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) px.le).trans
  rw [←integral_const_mul]
  obtain ⟨intH,leH⟩ := total_mass g.circ
  apply le_trans _ (mul_le_mul_of_nonneg_left leH
    (by unfold toll; positivity : 0 ≤ (1/k^2)*toll C c T))
  rw [←integral_const_mul]
  apply integral_mono (hi.norm.const_mul x) (intH.const_mul _)
  intro t
  dsimp only
  rw [norm_mul,mul_left_comm]
  apply (mul_le_mul (amp t) (cauchy px (posD g t) (ps t) pk (lip t) (z t)
    (unit t) (chord t)) (by positivity) ((norm_nonneg _).trans (amp t))).trans
  rw [mul_left_comm,←mul_assoc]
  have z1 := mul_le_mul_of_nonneg_left (localCost g pC pc pt floor t)
    (show 0 ≤ 1/k^2 by positivity)
  unfold H at z1
  convert z1 using 1 <;> ring

/-- Scalar payment. The amplitude identity for the ideal window is
Y*w = K*D*H. Angle conventions and analytic comparison factors enter L. -/
theorem pay {K : ℝ} (t : ℝ) (pk : 0 < K)
    {A B V q L e : ℝ} (hA : 0 ≤ A) (_hl : 0 ≤ L)
    (size : A ≤ L*weight g K t) (speed : B ≤ e*g.Y t/g.D t)
    (pe : 0 ≤ e) (spend : L*e ≤ q) (fund : q*K*H g t ≤ V) :
    A*B ≤ V := by
  have py := posY g t
  have pd := posD g t
  have ph := posH g t
  apply (mul_le_mul_of_nonneg_left speed hA).trans
  apply (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ e*g.Y t/g.D t)).trans
  apply le_trans _ fund
  apply le_trans _ (mul_le_mul_of_nonneg_right spend (show 0 ≤ K*H g t by positivity)
    |>.trans_eq (mul_assoc q K (H g t)).symm)
  unfold weight
  exact le_of_eq (by field_simp)

end OneWindow
