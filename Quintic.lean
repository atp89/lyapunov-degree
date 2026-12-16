module

public import Cover

@[expose] public section

open Real Collision
noncomputable section
namespace DegreeLaw.Pair
def spin (x y : ℝ) := (x^2+y^2)^2
def radial (a b d x y : ℝ) :=
  -lin a b*2*x*y*(x^2+y^2)-8*quad a b*x*y*(x^2-y^2)-d*spin x y
def X (a b d x y : ℝ) := radial a b d x y*x-spin x y*y
def Z (a b d x y : ℝ) := radial a b d x y*y+spin x y*x

theorem rotates (a b d : ℝ) : Rotates (X a b d) (Z a b d) (drift a b d) := by
  intro t r hr
  have c : (r*cos t)^2+(r*sin t)^2=r^2 := by rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  have s : spin (r*cos t) (r*sin t)=r^4 := by unfold spin;rw [c];ring
  have u : radial a b d (r*cos t) (r*sin t) = r^4*drift a b d t := by
    rw [radial,c,s,drift,show 4*t=2*(2*t) by ring,sin_two_mul (2*t),cos_two_mul',sin_two_mul]
    ring
  refine ⟨r^4,by positivity,?_⟩
  unfold X Z
  rw [s,u]
  constructor <;> ring

def cert (a b d : ℝ) (j : ℕ) := PolynomialCert (X a b d) (Z a b d) j

theorem quintic_lower :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ a b : ℝ, 0 ≤ b → b ≤ 1 → size a b ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, cert a b d j → scale (size a b) d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := uniform
  exact ⟨B,τ,hb,pt,fun a b bn bo sm d hd j h =>
    v a b bn bo sm d hd j ((cartesian (rotates a b d)).mp h)⟩

theorem limit_point :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a d : ℝ, 0 < d → ∀ j, cert a 0 d j → d⁻¹ ≤ B*j := by
  obtain ⟨B,hb,v⟩ := no_lift
  exact ⟨B,hb,fun a d hd j h => v a d hd j ((cartesian (rotates a 0 d)).mp h)⟩

theorem merged :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 16*b^5 ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, cert 0 b d j → scale (16*b^5) d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := coincident
  exact ⟨B,τ,hb,pt,fun b bn bo sm d hd j h =>
    v b bn bo sm d hd j ((cartesian (rotates 0 b d)).mp h)⟩

def bounded (a b d B C : ℝ) : Prop :=
  ∃ D : ℕ, cert a b d D ∧ (∀ j, cert a b d j → D ≤ j) ∧
    1 ≤ B*D*d ∧ (D:ℝ)*d ≤ C

theorem window :
    ∃ B C τ : ℝ, 0 < B ∧ 0 < C ∧ 0 < τ ∧
    ∀ a b d : ℝ, 0 ≤ b → b ≤ 1 → 0 < d → d ≤ 1 →
    size a b ≤ τ → size a b ≤ d → |lin a b| ≤ d/2 → bounded a b d B C := by
  classical
  obtain ⟨B,τ,hb,pt,v⟩ := quintic_lower
  obtain ⟨C,pc,hi⟩ := near_upper
  refine ⟨2*B,C,τ,by linarith,pc,pt,?_⟩
  intro a b d bn bo hd cap sm low small
  have pn : 0 ≤ size a b := by unfold size;positivity
  obtain ⟨j,hj,h⟩ := hi a b d hd cap small
  have t : cert a b d j := (cartesian (rotates a b d)).mpr hj
  have wit : ∃ k, cert a b d k := ⟨j,t⟩
  let k := Nat.find wit
  have hk : cert a b d k := Nat.find_spec wit
  refine ⟨k,hk,fun i hi => Nat.find_min' wit hi,?_,?_⟩
  · have mul := mul_le_mul_of_nonneg_right (v a b bn bo sm d hd k hk)
      (show 0 ≤ d+size a b by positivity)
    have pb := zero_lt_one.trans_le hb
    linarith only [mul,Collision.base pn hd,
      mul_le_mul_of_nonneg_left low (show 0 ≤ B*k by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k ≤ j from Nat.find_min' wit t) : (k:ℝ) ≤ j) hd.le).trans h

theorem antipodal :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → bounded (π/2) 0 d B C := by
  obtain ⟨B,C,τ,pb,pc,pt,h⟩ := window
  refine ⟨B,C,pb,pc,?_⟩
  intro d hd cap
  exact h _ _ _ le_rfl zero_le_one hd cap (by simpa [size] using pt.le)
    (by simpa [size] using hd.le) (by simp [lin,cos_pi_div_two];positivity)
end DegreeLaw.Pair
