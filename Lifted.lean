module

public import CriticalLaw
public import Modes

@[expose] public section

open Real
noncomputable section
namespace Collision
def lifted (b d t : ℝ) := b*cos (2*t) - d

private theorem extend {j n : ℕ} {u : ℝ → ℝ} (h : Slice (2*j) u) (le : j ≤ n) :
    Slice (2*n) u := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [Nat.mul_succ];exact pad ih

/-- Rounding the amplitude and padding the degree costs at most one
additional unit in the product n*d. The same constant works down to b=0. -/
theorem round_up {C b d : ℝ} (hc : 1 ≤ C)
    (law : ∀ d : ℝ, 0 < d → d ≤ 1 → Estimates (critical d) 0 d C)
    {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b) (hu : b ≤ 1)
    (hit : C + 1 < n*d) : Hom (lifted b d) (2*n) true := by
  let k := ⌊(n:ℝ)*b⌋₊
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have le : (k:ℝ) ≤ n*b := Nat.floor_le (by positivity)
  have lt : (n:ℝ)*b < k+1 := Nat.lt_floor_add_one _
  have kn : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by nlinarith)
  by_cases sm : (k:ℝ) ≤ C
  · have one := extend (j:=0) (n:=n) (u:=fun _ => 1) (form_slice (Cubic.Form.const 1)) (Nat.zero_le _)
    refine ⟨_,one,fun _ => one_pos,?_⟩
    intro t
    simp [drift,lifted]
    have a := mul_le_mul_of_nonneg_left (cos_le_one (2*t)) (show 0 ≤ (n:ℝ)*b by positivity)
    linarith
  have kp : (0:ℝ) < k := by linarith
  let r := min (k:ℝ) (n*d-1)
  have cr : C < r := lt_min (by linarith) (by linarith)
  have pr : 0 < r := by linarith
  have rk : r ≤ k := min_le_left _ _
  have rd : r ≤ n*d-1 := min_le_right _ _
  have h := (law (r/k) (by positivity) ((div_le_one kp).mpr rk)).2 k
    (by exact_mod_cast kp)
  have eq : (k:ℝ)*(r/k) = r := by field_simp
  obtain ⟨u,sl,p,dr⟩ := h (by simpa [eq] using cr)
  refine ⟨u,extend sl kn,p,?_⟩
  intro t
  have a : ((n:ℝ)*b-k)*cos (2*t) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (cos_le_one (2*t)) (sub_nonneg.mpr le)
    linarith
  have cmp : (n:ℝ)*lifted b d t ≤ k*critical (r/k) t := by
    unfold lifted critical
    linarith only [a,rd,eq]
  have x := dr t
  simp only [drift,ite_true,Nat.cast_mul,Nat.cast_ofNat] at x ⊢
  linarith only [x,mul_le_mul_of_nonneg_right cmp (p t).le]

theorem compare_hom {G H : ℝ → ℝ} {D : ℕ} {a : Bool}
    (ord : ∀ t, G t ≤ H t) (h : Hom H D a) : Hom G D a := by
  obtain ⟨p,sl,hp,dr⟩ := h
  refine ⟨p,sl,hp,?_⟩
  intro t
  have cmp : drift G D p t ≤ drift H D p t :=
    add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ord t) (Nat.cast_nonneg D)) (hp t).le) _
  specialize dr t
  split at dr <;> rename_i h <;> simp only [h,↓reduceIte] <;> first | exact cmp.trans dr | exact cmp.trans_lt dr

theorem upper_window {d s B : ℝ} {n : ℕ} (pb : 0 < B) (hs : s ≤ d)
    (hit : B*exp (-(n*s/B)) < n*d) : B < 2*(n:ℝ)*d := by
  have g := mul_le_mul_of_nonneg_left (add_one_le_exp (-(n*s/B))) pb.le
  have q : B * (-(n*s/B)+1) = B - n*s := by field_simp; ring
  rw [q] at g
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

/-- Both estimates in an explicit neighborhood of criticality. No
smoothness of the intermediate profile is needed for this implication. -/
theorem window_estimates (K : ℝ) (hk : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (G : ℝ → ℝ) (b d s : ℝ), 0 ≤ b → b ≤ 1 → 0 < d →
      0 ≤ s → s ≤ d → (∀ t, critical (K*d) t ≤ G t) →
      (∀ t, G t ≤ lifted b d t) → Estimates G s d B := by
  obtain ⟨C,hc,law⟩ := critical_estimates
  let B := C*K + 2*(C+1)
  have pc : 0 < C := by linarith
  have pk : 0 < K := by linarith
  have ck : K ≤ C*K := by nlinarith
  have bc : C*K ≤ B := by unfold B; linarith
  have bu : 2*(C+1) ≤ B := by unfold B; linarith
  have pb : 0 < B := by linarith
  refine ⟨B,by linarith,?_⟩
  intro G b d s hb hu hd hs sd lo hi
  constructor
  · intro n hn h
    have ge : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ pb]
    apply (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left bc (by positivity : 0 ≤ (n:ℝ)*d))
    by_cases sm : K*d ≤ 1
    · have a := (law (K*d) (by positivity) sm).1 n hn (compare_hom lo h)
      simp only [mul_zero,neg_zero,exp_zero,div_le_iff₀ pc] at a
      linarith only [a]
    · have a : 1 ≤ (n:ℝ)*d*K := by nlinarith [mul_le_mul_of_nonneg_right ge (by positivity : 0 ≤ K*d)]
      linarith only [a,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ)*d*K)]
  · intro n hn h
    apply compare_hom hi
    exact round_up hc law hn hb hu (by linarith [upper_window pb sd h])

theorem lifted_estimates (K : ℝ) (hk : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b d s : ℝ, 0 ≤ b → b ≤ 1 → 0 < d →
      0 ≤ s → s ≤ d → 1-b ≤ (K-1)*d → Estimates (lifted b d) s d B := by
  obtain ⟨B,hB,f⟩ := window_estimates K hk
  refine ⟨B,hB,?_⟩
  intro b d s hb hu hd hs sd near
  refine f _ b d s hb hu hd hs sd ?_ (fun _ => le_rfl)
  intro t
  unfold critical lifted
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (2*t)) (sub_nonneg.mpr hu)]
end Collision
