module

public import Header

@[expose] public section

noncomputable section
namespace Balanced
/-- Log-monomial score, compared to a normalized closest site.
The penalty is the upper bound obtained using just one denominator term. -/
def Pass (p a b c : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ y → z ≤ y →
    max 0 z + p*(x+y-z) + min 0 (a*x + b*y + c*z) ≤ 0

theorem sufficient (p : ℝ) : Pass p (-p) (-(p+1)) p := by
  intro x y z hy hz
  linarith only [max_le hy hz,min_le_right (0:ℝ) (-p*x + -(p+1)*y + p*z)]

theorem necessary {p a b c : ℝ} (hp : 0 < p) (h : Pass p a b c) :
    p + 1 ≤ -b := by
  have g : a+c ≥ 0 := by
    by_contra! neg
    let x := 1 + a/(a+c)
    let z := - |x| - 1
    have hz : z ≤ 0 := by unfold z; linarith [abs_nonneg x]
    have q := h (z+1) 0 z le_rfl hz
    have e : (a+c)*x = a+c+a := by unfold x; rw [mul_add,mul_one,mul_div_cancel₀ _ neg.ne]
    have ge : 0 ≤ a*(z+1)+b*0+c*z := by
      have ux : (a+c)*z ≥ -a := by
        have lx : z ≤ -x := by unfold z; linarith [le_abs_self x]
        linarith [mul_le_mul_of_nonpos_left lx neg.le]
      linarith
    rw [min_eq_left ge,max_eq_left hz] at q
    linarith
  have q := h 1 1 1 zero_le_one le_rfl
  rw [max_eq_right zero_le_one] at q
  rcases min_choice (0:ℝ) (a*1+b*1+c*1) with e|e <;> rw [e] at q <;> linarith

theorem even_optimal (m J : ℕ) {a c : ℝ}
    (h : Pass (2*(m:ℝ)+2) a (-(2*(J:ℝ))) c) : m+2 ≤ J := by
  have y := necessary (by positivity) h
  have r : 2*m+2+1 ≤ 2*J := by exact_mod_cast (show 2*(m:ℝ)+2+1 ≤ 2*(J:ℝ) by linarith)
  omega

theorem reject_initial : ¬Pass 4 (-16) (-2) 4 := by
  intro h
  have a := h 0 1 0 zero_le_one zero_le_one
  norm_num at a
end Balanced
