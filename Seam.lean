module

public import Strip

@[expose] public section

open Finset Balanced Real
noncomputable section
namespace Ordered.Frame
variable {m : ℕ} (f : Frame m) {q g : ℝ}
/-- If v lies strictly inside the principal interval, reduction modulo 2π is unique. -/
theorem principal {y v : ℝ} (p : |y| ≤ π) (small : |v| < π)
    (cong : ∃ k : ℤ, y = v + 2*π*k) : y = v := by
  obtain ⟨k,e⟩ := cong
  obtain ⟨l,r⟩ := abs_le.mp p
  obtain ⟨a,b⟩ := abs_lt.mp small
  rcases lt_trichotomy k 0 with neg|zero|pos
  · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [pi_pos]
  · simp [zero] at e;exact e
  · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [pi_pos]
/-- Positions are lifted in nondecreasing order with at least 2g left across the seam. -/
theorem from_lifts (x pos : Fin m → ℝ) (sx : ∀ i, f.s i = |x i|)
    (span : ∀ j i, j < i → pos i - pos j ≤ 2*π-2*g)
    (metric : ∀ j i, j < i → f.a j i = min (pos i-pos j) (2*π-(pos i-pos j)))
    (cong : ∀ j i, ∃ k : ℤ, f.y j = x i+(pos i-pos j)+f.h j+2*π*k)
    (pg : 0 < g) (mg : g ≤ 1/4) (pq : 0 < q) (oq : q ≤ 1)
    (budget : (m:ℝ)*(q*(2*C)) ≤ 1/32)
    (small : ∀ i, f.h i ≤ q^m*q*g) : f.Cut q g := by
  have sm (i) : f.h i ≤ g :=
    (small i).trans (mul_le_of_le_one_left pg.le
      ((mul_le_of_le_one_left pq.le (pow_le_one₀ pq.le oq)).trans oq))
  have pi : 2 ≤ π := by
    have := Real.sin_le (x:=π/2) (by positivity)
    rw [Real.sin_pi_div_two] at this
    linarith
  refine ⟨pq,oq,budget,pg,small,fun i => by linarith [sm i],?_,?_⟩
  · intro i hi
    have u := hi.2
    rw [sx i] at u
    have e := principal (f.yp i) (v:=x i+(pos i-pos i)+f.h i)
      (by rw [abs_lt];constructor <;> linarith [sm i,f.hp i,(abs_le.mp u).1,(abs_le.mp u).2])
      (cong i i)
    simp [e,sx]
  · intro i j hi lt
    by_cases h : g ≤ f.s j
    · exact Or.inl h
    right
    have u : f.a j i < 2*g := by linarith [hi.2,sm i,f.ta j i]
    have v := metric j i lt
    have w : f.a j i = pos i-pos j := by
      have z := span j i lt
      rcases le_total (pos i-pos j) (2*π-(pos i-pos j)) with l|r
      · rwa [min_eq_left l] at v
      · rw [min_eq_right r] at v;linarith
    have l := hi.2
    rw [sx i] at l
    have e := principal (f.yp j) (v:=x i+(pos i-pos j)+f.h j)
      (by rw [abs_lt];constructor <;>
        linarith [sm i,sm j,f.hp j,f.an j i,(abs_le.mp l).1,(abs_le.mp l).2]) (cong j i)
    rw [e,w,show x i+(pos i-pos j)+f.h j-(pos i-pos j+f.h j) = x i by ring,sx]
end Ordered.Frame
