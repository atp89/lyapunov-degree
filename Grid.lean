module

public import Compare

@[expose] public section

open Finset
noncomputable section
namespace Ordered
variable {m : ℕ}
/-- Any one site can exclude at most one probe. -/
theorem clear (d : Fin (m+1) → Fin m → ℝ) (v : ℝ)
    (sep : ∀ k l, k ≠ l → ∀ j, 2*v ≤ d k j + d l j) :
    ∃ k, ∀ j, v ≤ d k j := by
  by_contra! h
  choose bad hb using h
  have inj : Function.Injective bad := by
    intro k l e
    by_contra ne
    have := hb k
    rw [e] at this
    linarith [hb l,sep k l ne (bad l)]
  have p := Fintype.card_le_of_injective bad inj
  simp at p
def volume (u : Fin m → ℝ) := ∏ j, (u j)^2
theorem amplified (i : Fin m) (u d : Fin m → ℝ) {c L : ℝ}
    (hu : ∀ j, 0 ≤ u j) (pc : 1 ≤ c) (pl : 0 < L)
    (up : ∀ j, u j ≤ c*d j) (gain : L*u i ≤ 2*d i) (pd : 0 ≤ d i) :
    (L/2)^2*volume u ≤ (c^2)^m*volume d := by
  let w := fun j => if j=i then L/2*u j else u j
  have nw : ∀ j, 0 ≤ w j := by
    intro j
    have := hu j
    unfold w;split <;> positivity
  have le : ∀ j, w j ≤ c*d j := by
    intro j
    by_cases h : j=i
    · subst j;simp [w];nlinarith
    · simpa [w,h] using up j
  have p := scale_prod nw le
  have e : (∏ j, w j^2) = (L/2)^2*volume u := by
    unfold volume
    rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase univ (fun j => (u j)^2) (mem_univ i)]
    have q : ∏ j ∈ univ.erase i, w j^2 = ∏ j ∈ univ.erase i, u j^2 := by
      exact prod_congr rfl fun j hj => by simp [w,(mem_erase.mp hj).1]
    rw [q];simp [w,mul_pow,mul_assoc]
  rwa [e] at p
theorem probe (i : Fin m) (u : Fin m → ℝ) (d : Fin (m+1) → Fin m → ℝ)
    {R L v c : ℝ} (pL : 1 ≤ L) (pc : 1 ≤ c)
    (hu : ∀ j, 0 ≤ u j) (dn : ∀ k j, 0 ≤ d k j)
    (short : u i ≤ 2*R) (long : ∀ k, L*R ≤ d k i)
    (tri : ∀ k j, u j ≤ d k j + 3*(L*R))
    (size : 3*(L*R) ≤ (c-1)*v)
    (sep : ∀ k l, k ≠ l → ∀ j, 2*v ≤ d k j + d l j) :
    ∃ k, (L/2)^2*volume u ≤ (c^2)^m*volume (d k) := by
  obtain ⟨k,hk⟩ := clear d v sep
  refine ⟨k,amplified i u (d k) hu pc (by linarith) ?_ ?_ (dn k i)⟩
  · intro j
    nlinarith [tri k j,mul_le_mul_of_nonneg_left (hk j) (show 0 ≤ c-1 by linarith)]
  · nlinarith [long k]
theorem proxy (i : Fin m) (b s : Fin m → ℝ) (a : Fin m → Fin m → ℝ)
    (bn : ∀ j, 0 ≤ b j) (sn : ∀ j, 0 ≤ s j) (an : ∀ j k, 0 ≤ a j k)
    (tri : ∀ j, a i j ≤ s i+s j) (near : ∀ j, b i+s i ≤ b j+s j) :
    Collision.mass (b i) (fun j => a i j+b j) ≤
      4^m*((b i+s i)*volume (fun j => b j+s j)) := by
  have cmp := scale_prod (u:=fun j => b i+(a i j+b j)) (v:=fun j => b j+s j) (a:=2)
    (fun j => by linarith [bn i,bn j,an i j]) (fun j => by linarith [tri j,near j])
  norm_num at cmp
  rw [Collision.mass,mul_left_comm (4^m)]
  exact mul_le_mul (le_add_of_nonneg_right (sn i)) cmp
    (prod_nonneg fun _ _ => sq_nonneg _) (add_nonneg (bn i) (sn i))
end Ordered
