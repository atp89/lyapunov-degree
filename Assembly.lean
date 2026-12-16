module

public import LocalGrowth
public import Construction

@[expose] public section

open Real
noncomputable section
namespace Collision
variable {G : ℝ → ℝ} {d s B : ℝ}

theorem weak_mul {k j : ℕ} (a : Hom G k false) (b : Hom G j false) :
    Hom G (k+j) false := by
  obtain ⟨u,su,pu,du⟩ := a
  obtain ⟨v,sv,pv,dv⟩ := b
  refine ⟨_,slice_mul su sv,fun t => mul_pos (pu t) (pv t),?_⟩
  intro t
  have x : (k:ℝ)*G t*u t + deriv u t ≤ 0 := du t
  have y : (j:ℝ)*G t*v t + deriv v t ≤ 0 := dv t
  change ((k+j:ℕ):ℝ)*G t*(u t*v t) + deriv (u*v) t ≤ 0
  rw [((su.2 t).hasDerivAt.mul (sv.2 t).hasDerivAt).deriv,Nat.cast_add]
  linarith only [mul_nonpos_of_nonpos_of_nonneg x (pv t).le,
    mul_nonpos_of_nonpos_of_nonneg y (pu t).le]

theorem weak_power {k : ℕ} (h : Hom G k false) (m : ℕ) :
    Hom G (m*k) false := by
  induction m with
  | zero =>
    rw [zero_mul]
    exact ⟨_,form_slice (Cubic.Form.const 1),fun _ => one_pos,by simp [drift]⟩
  | succ m ih => rw [Nat.succ_mul]; exact weak_mul ih h

/-- Inputs only for degrees at or above N. The constant in the final
inequality is uniform once the profile estimates have uniform constants. -/
def patchFamily (G : ℝ → ℝ) (s d L c : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ Q W, Weight G d (2*n) Q W ∧
    Nonempty (Patch (phase (2*n) Q W) L c (n*s))

def blockFamily (G : ℝ → ℝ) (s d A : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ cost : ℝ, cost ≤ A*exp (-(n*s/A)) ∧
    ∃ (ι : Type) (_fi : Fintype ι) (E : ι → Type) (_ng : ∀ i, NormedAddCommGroup (E i)),
    (∀ i, CompleteSpace (E i)) ∧ Nonempty (Blocks G n d cost E)

theorem assemble {N : ℕ} {L c A : ℝ}
    (hn : 0 < N) (hl : 0 ≤ L) (hc : 0 ≤ c) (ha : 0 < A)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (patch : patchFamily G s d L c N) (blocks : blockFamily G s d A N)
    (ba : A ≤ B) (bn : 2*(N:ℝ) ≤ B)
    (bl : 4*(1+L+c)*N ≤ B) (be : 4*π*exp (4*(1+L+c))*N ≤ B) :
    Estimates G s d B := by
  have pb := ha.trans_le ba
  have pn : (0:ℝ) < N := by exact_mod_cast hn
  constructor
  · intro n np h
    have big : N ≤ N*n := by simpa using Nat.mul_le_mul_left N np
    obtain ⟨Q,W,w,⟨p⟩⟩ := patch (N*n) big
    have u := weak_power h N
    rw [show N*(2*n) = 2*(N*n) by ring] at u
    have r := lower_raw w (localTest p hl hc (by positivity)) hd (by omega) u
    push_cast at r
    rw [div_le_iff₀ pb]
    apply le_trans _ (mul_le_mul_of_nonneg_left be (by positivity : 0 ≤ (n:ℝ)*d))
    let C := 4*(1+L+c)
    apply le_trans (b := exp (-(C+C*(N*n*s))) * exp C)
    · rw [←exp_add,exp_le_exp]
      unfold C
      linarith only [mul_le_mul_of_nonneg_right bl (by positivity : 0 ≤ (n:ℝ)*s)]
    · unfold C
      linarith only [mul_le_mul_of_nonneg_right r (exp_pos (4*(1+L+c))).le]
  · intro n np hit
    have ns : (n:ℝ)*s ≤ n := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
    have nd : (n:ℝ)*d ≤ n := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
    have big : N ≤ n := by
      have g := mul_le_mul_of_nonneg_left (add_one_le_exp (-(n*s/B))) pb.le
      have q : B * (-(n*s/B)+1) = B - n*s := by field_simp; ring
      rw [q] at g
      exact_mod_cast (show (N:ℝ) ≤ n by linarith)
    obtain ⟨cost,hcst,ι,fi,E,ng,cp,⟨b⟩⟩ := blocks n big
    have h : A*exp (-(n*s/A)) ≤ B*exp (-(n*s/B)) := by
      apply mul_le_mul ba _ (exp_pos _).le pb.le
      exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) ha ba))
    exact construct b ((hcst.trans h).trans_lt hit)
end Collision
