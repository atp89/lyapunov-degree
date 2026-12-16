module

public import Mass
public import Header

@[expose] public section

open Finset
noncomputable section
namespace Collision
variable {m : ℕ} {u : Fin m → ℝ}
theorem mass_floor (hu : ∀ j, 0 ≤ u j) {a : ℝ} (ha : 0 ≤ a) :
    a^(2*m+1) ≤ mass a u := by
  have cmp : (∏ _j : Fin m, a^2) ≤ ∏ j, (a+u j)^2 :=
    prod_le_prod₀ (by intros; positivity)
      (fun j _ => pow_le_pow_left₀ ha (le_add_of_nonneg_right (hu j)) _)
  rw [prod_const,card_univ,Fintype.card_fin,←pow_mul] at cmp
  rw [pow_succ',mass]
  exact mul_le_mul_of_nonneg_left cmp ha

theorem mass_strict (hu : ∀ j, 0 ≤ u j) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) :
    mass a u < mass b u := by
  have p := ha.trans_lt ab
  have cmp : (∏ j, (a+u j)^2) ≤ ∏ j, (b+u j)^2 :=
    prod_le_prod₀ (by intros; positivity) (fun j _ =>
      pow_le_pow_left₀ (add_nonneg ha (hu j)) (by linarith) _)
  have bp : 0 < ∏ j, (b+u j)^2 := prod_pos (fun j _ => by have := hu j; positivity)
  exact (mul_le_mul_of_nonneg_left cmp ha).trans_lt (mul_lt_mul_of_pos_right ab bp)

theorem radius_exists (hu : ∀ j, 0 ≤ u j) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃! h : ℝ, 0 < h ∧ mass h u = t := by
  have co : Continuous (fun x => mass x u) := by unfold mass;fun_prop
  have r := mass_floor hu (a:=1) zero_le_one
  rw [one_pow] at r
  obtain ⟨h,hh,eq⟩ := intermediate_value_Icc zero_le_one co.continuousOn
    (show t ∈ Set.Icc (mass 0 u) (mass 1 u) from
      ⟨by simpa [mass] using ht.le,ht1.trans r⟩)
  change mass h u = t at eq
  have p : 0 < h := lt_of_le_of_ne hh.1 (by intro a; rw [←a] at eq; simp [mass] at eq; linarith)
  refine ⟨h,⟨p,eq⟩,?_⟩
  rintro y ⟨py,ey⟩
  rcases lt_trichotomy y h with lt|same|gt
  · linarith [mass_strict hu py.le lt]
  · exact same
  · linarith [mass_strict hu p.le gt]

/-- At the site realizing ρ=mass b u, the radius is max(b,h)
with h determined at mass 1/n. No separation assumption occurs. -/
theorem radius_control (hu : ∀ j, 0 ≤ u j) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ b ≤ r ∧
       (n:ℝ)*mass r u = max 1 (n*mass b u) ∧
       r^(2*m+1) ≤ max (1/(n:ℝ)) (mass b u) := by
  have ge : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  obtain ⟨h,⟨ph,eq⟩,_⟩ := radius_exists hu (t:=1/n) (by positivity) ((div_le_iff₀ pn).mpr (by linarith))
  have a : mass (max b h) u = max (1/(n:ℝ)) (mass b u) := by
    rw [←eq]
    rcases lt_trichotomy b h with l|e|g
    · rw [max_eq_right l.le,max_eq_left (mass_strict hu hb l).le]
    · rw [e,max_self,max_self]
    · rw [max_eq_left g.le,max_eq_right (mass_strict hu ph.le g).le]
  refine ⟨max b h,ph.trans_le (le_max_right _ _),le_max_left _ _,?_,
    (mass_floor hu (hb.trans (le_max_left _ _))).trans_eq a⟩
  rw [a,mul_max_of_nonneg _ _ pn.le,show (n:ℝ)*(1/n)=1 by field_simp]

theorem uniform_radius (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (τ : ℝ), 0 < N ∧ 0 < τ ∧
    ∀ n : ℕ, N ≤ n → ∀ r ρ : ℝ, 0 ≤ r → ρ ≤ τ →
      r^(2*m+1) ≤ max (1/(n:ℝ)) ρ → r ≤ ε := by
  let τ := ε^(2*m+1)
  have pt : 0 < τ := by unfold τ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/τ)
  have pn : (0:ℝ) < N := lt_trans (by positivity) hN
  refine ⟨N,τ,by exact_mod_cast pn,pt,?_⟩
  intro n hn r ρ _ sm h
  have ge : (N:ℝ) ≤ n := by exact_mod_cast hn
  have l : 1/(n:ℝ) ≤ τ := (div_le_iff₀ (pn.trans_le ge)).mpr
    (by linarith [(div_lt_iff₀ pt).mp (hN.trans_le ge)])
  by_contra! big
  exact (not_lt_of_ge (h.trans (max_le l sm))) (pow_lt_pow_left₀ big he.le (by omega))
end Collision
