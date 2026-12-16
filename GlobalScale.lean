module

public import Probes

@[expose] public section

open Real Collision Ordered Finset
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M e L : ℝ}
/-- All quantities depend only on the class, never on a site configuration. -/
structure Constants (m : ℕ) (p M e L : ℝ) : Prop where
  pp : 0 < p
  pm : 0 < M
  pe : 0 < e
  se : e ≤ 1
  cap : e*(1+π) ≤ 1
  tiny : (M*13^m+M)*e*J^m ≤ p/2
  pl : 1 ≤ L
  big : ((4*M+8)/p)*(((1+6*(m:ℝ))^2)^m*J^m) < (L/2)^2

theorem constants (m : ℕ) (pp : 0 < p) (pm : 0 < M) :
    ∃ e L, Constants m p M e L := by
  let V := (M*13^m+M)*J^m
  let T := ((4*M+8)/p)*(((1+6*(m:ℝ))^2)^m*J^m)
  have pj := jp
  have v : 0 < V := by unfold V;positivity
  have t : 0 < T := by unfold T;positivity
  let e := min (1/(1+π)) (p/2/V)
  have cap : e*(1+π) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have pe : 0 < e := by unfold e;positivity
  refine ⟨e,2*(T+1),pp,pm,pe,by nlinarith [pi_pos],cap,?_,by linarith,?_⟩
  · have h : e*V ≤ p/2 := (le_div_iff₀ v).mp (min_le_right _ _)
    unfold V at h;linarith
  · change T < _
    nlinarith
namespace Profile
variable (P : Profile m p M)
/-- Taking one infimum over actual doubling pairs and cap values avoids any
assumption that a nearest doubling point exists. -/
def costs : Set ℝ := {z | ∃ x w : ℝ, (w=1 ∨ ∃ y, w=arc x y ∧ 2*P.U x ≤ P.U y) ∧ z=w*P.U x}
def sigma := sInf P.costs
theorem nonempty : P.costs.Nonempty := ⟨_,0,1,Or.inl rfl,rfl⟩
theorem nonneg (pp : 0 < p) : ∀ z ∈ P.costs, 0 ≤ z := by
  rintro z ⟨x,w,h,rfl⟩
  apply mul_nonneg _ (P.U_nn pp x)
  rcases h with rfl|⟨y,rfl,_⟩
  · exact zero_le_one
  · exact arc_nn _ _
theorem sigma_nn (pp : 0 < p) : 0 ≤ P.sigma := le_csInf P.nonempty (P.nonneg pp)
theorem sigma_cap (pp : 0 < p) (x) : P.sigma ≤ P.U x :=
  csInf_le ⟨0,P.nonneg pp⟩ (show P.U x ∈ P.costs from ⟨x,1,Or.inl rfl,(one_mul _).symm⟩)
theorem sigma_hit (pp : 0 < p) (x y) (hit : 2*P.U x ≤ P.U y) :
    P.sigma ≤ arc x y*P.U x :=
  csInf_le ⟨0,P.nonneg pp⟩ (show _ ∈ P.costs from ⟨x,arc x y,Or.inr ⟨y,rfl,hit⟩,rfl⟩)
theorem sigma_lower (c : Constants m p M e L) :
    p*e*P.rho ≤ 4^m*J^m*P.sigma := by
  have pj := jp
  have pos : 0 < (4:ℝ)^m*J^m := by positivity
  rw [mul_comm (4^m*J^m),←div_le_iff₀ pos]
  apply le_csInf P.nonempty
  rintro z ⟨x,w,h,rfl⟩
  rw [div_le_iff₀ pos,mul_comm (w*_)]
  obtain ⟨i,_,mn⟩ := exists_min_image univ (fun j => P.b j+P.s x j)
    ⟨⟨0,P.many⟩,mem_univ _⟩
  have wn : 0 ≤ w := by
    rcases h with rfl|⟨y,rfl,_⟩
    · exact zero_le_one
    · exact arc_nn _ _
  apply cost_lower i P.b (P.s x) (fun j k => arc (P.a j) (P.a k)) P.bn P.bo
    (fun _ => arc_nn _ _) (fun _ => principal _) (fun _ _ => arc_nn _ _)
    (fun j => by unfold s;rw [arc_symm x (P.a i)];exact arc_tri _ _ _)
    (fun j => mn j (mem_univ _)) c.pp (P.ap x) c.pe c.se c.cap c.tiny wn _ (P.least i)
  rcases h with h|⟨y,rfl,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨P.s y,P.A y,fun _ => arc_nn _ _,fun j => (arc_lip y x (P.a j)).trans_eq (arc_symm y x),
      c.pp.trans_le (P.ap y),P.cap y,?_,h⟩
    intro w
    apply le_of_mul_le_mul_left _ (show 0 < 1+π by positivity)
    linarith only [P.lip x y,mul_le_mul_of_nonneg_left w c.pm.le]
theorem sigma_upper (c : Constants m p M e L) :
    P.sigma ≤ (2*L*M)*P.rho := by
  let i := P.index
  let R := P.b i
  have pr : 0 ≤ R := P.bn i
  have u := P.origin c.pp i pr
  have id : P.rho = R*volume (P.factors i R) := rfl
  rw [id]
  have pl := c.pl
  have pm := c.pm
  have v : 0 ≤ volume (P.factors i R) := prod_nonneg (fun _ _ => sq_nonneg _)
  by_cases large : 1 ≤ 2*L*R
  · apply (P.sigma_cap c.pp (P.a i)).trans
    linarith only [u,mul_le_mul_of_nonneg_right large (mul_nonneg pm.le v)]
  have tiny : 2*L*R ≤ π := by
    have := Real.sin_le (x:=π/2) (by positivity)
    rw [sin_pi_div_two] at this;linarith
  rcases pr.eq_or_lt with z|r
  · have h : volume (P.factors i R) = 0 := by
      apply prod_eq_zero (mem_univ i)
      have er : P.b i = 0 := z.symm
      simp [factors,off,arc_self,er,←z]
    rw [h] at u ⊢
    linarith [P.sigma_cap c.pp (P.a i)]
  let S := P.samples i pl r (le_refl R) tiny
  have a : ((2*M)/p)*((S.c^2)^m*J^m) < (S.L/2)^2 := by
    apply lt_of_le_of_lt _ c.big
    have pj := jp
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) c.pp.le) (by positivity)
  apply cost_upper S c.pp a u
  intro k hit
  let y := P.point i L R k
  have nn := (raw_bounds P.bn P.bo (s:=P.s y) (fun _ => arc_nn _ _) (fun _ => principal _)).1
  have h : 2*P.U (P.a i) ≤ P.U y :=
    hit.trans (mul_le_mul_of_nonneg_right (P.ap y) nn)
  apply (P.sigma_hit c.pp _ _ h).trans
  apply mul_le_mul_of_nonneg_right _ (P.U_nn c.pp _)
  rw [arc_symm]
  exact (P.dist_point i pl r tiny k).trans_le (span P.many pl r k).2
end Profile
end DegreeLaw
