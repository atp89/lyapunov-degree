module

public import RealMatch

@[expose] public section

open Real Collision Metric Finset
noncomputable section
namespace DegreeLaw
variable {x y d K : ℝ}
theorem decrease (nx : 0 ≤ x) (le : x ≤ y) (hd : 0 < d) :
    scale y d ≤ scale x d := by
  rcases (nx.trans le).eq_or_lt with h|h
  · have z : x=0 := by linarith
    rw [z,←h]
  rw [scale,ite_eq_right h.ne']
  rcases nx.eq_or_lt with e|e
  · rw [←e,scale,ite_eq_left rfl,div_le_iff₀ h,inv_mul_eq_div]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+y/d by positivity)]
  have l := Real.log_le_sub_one_of_pos (show 0 < (1+y/d)/(1+x/d) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (1+y/d)/(1+x/d)-1 = (y-x)/(d+x) by field_simp;ring] at l
  have b := Collision.base nx hd
  rw [scale,ite_eq_right e.ne',div_mul_eq_mul_div,le_div_iff₀ e,one_mul] at b
  rw [scale,ite_eq_right e.ne',div_le_div_iff₀ h e]
  have z := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < d+x)).mp l) nx
  apply le_of_mul_le_mul_right _ (show 0 < d+x by positivity)
  linarith only [z,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr le)]
theorem replace_scale (nx : 0 ≤ x) (ny : 0 ≤ y) (hd : 0 < d) (hk : 1 ≤ K)
    (le : x ≤ K*y) : scale y d ≤ K*scale x d := by
  have pk : 0 < K := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (decrease nx le hd) pk.le)
  rcases ny.eq_or_lt with h|h
  · rw [←h,mul_zero,scale,ite_eq_left rfl]
    exact le_mul_of_one_le_left (by positivity) hk
  rw [scale,ite_eq_right h.ne',scale,ite_eq_right (by positivity : K*y ≠ 0),
    show K*(log (1+K*y/d)/(K*y)) = log (1+K*y/d)/y by field_simp]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by
    gcongr;exact le_mul_of_one_le_left ny hk)) ny

theorem proxy_law (m : ℕ) {p M w : ℝ} (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, Cert (angular Y d) j → scale P.rho d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := lower_law m pp pm pw
  obtain ⟨e,L,c⟩ := constants m pp pm
  let K := max 1 (2*L*M)
  have hk : 1 ≤ K := le_max_left _ _
  have pk : 0 < K := by linarith
  refine ⟨K*B,τ/K,one_le_mul_of_one_le_of_one_le hk hb,by positivity,?_⟩
  intro P Y F sm d hd j h
  have u : P.sigma ≤ K*P.rho := (P.sigma_upper c).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) P.rho_nn)
  rw [mul_assoc]
  apply (replace_scale (P.sigma_nn pp) P.rho_nn hd hk u).trans
  exact mul_le_mul_of_nonneg_left (v P Y F (u.trans ((le_div_iff₀' pk).mp sm)) d hd j h) pk.le
end DegreeLaw
