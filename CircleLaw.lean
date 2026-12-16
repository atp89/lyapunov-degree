module

public import Costs
public import Assembly

@[expose] public section

open Real Collision Finset
noncomputable section
namespace DegreeLaw
theorem turn : 0 < 2*π := by positivity
def wind (x : ℝ) : ℤ := Classical.choose (existsUnique_add_zsmul_mem_Ico turn x (-π)).exists
def center (x : ℝ) := x + (wind x:ℝ)*(2*π)
def arc (x y : ℝ) := |center (x-y)|
theorem principal (x : ℝ) : |center x| ≤ π := by
  have v := Classical.choose_spec (existsUnique_add_zsmul_mem_Ico turn x (-π)).exists
  change x + wind x • (2*π) ∈ Set.Ico _ _ at v
  rw [zsmul_eq_mul] at v
  unfold center
  rw [abs_le]
  exact ⟨v.1,by linarith [v.2]⟩
theorem shortest (x : ℝ) (k : ℤ) : |center x| ≤ |x+(k:ℝ)*(2*π)| := by
  rcases lt_trichotomy k (wind x) with l|e|g
  · have a : (k:ℝ)+1 ≤ wind x := by exact_mod_cast (show k+1 ≤ wind x by omega)
    have h := (abs_le.mp (principal x)).2
    unfold center at h
    apply (principal x).trans
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right a pi_pos.le]
  · rw [e];exact le_rfl
  · have a : (wind x:ℝ)+1 ≤ k := by exact_mod_cast (show wind x+1 ≤ k by omega)
    have h := (abs_le.mp (principal x)).1
    unfold center at h
    apply (principal x).trans
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right a pi_pos.le]
theorem arc_le (x y : ℝ) : arc x y ≤ |x-y| := by simpa [arc] using shortest (x-y) 0
theorem arc_short {x y : ℝ} (h : |x-y| ≤ π) : arc x y = |x-y| := by
  refine le_antisymm (arc_le x y) ?_
  have u := shortest (x-y) 0
  rcases lt_trichotomy (wind (x-y)) 0 with l|e|g
  · have a : (wind (x-y):ℝ) ≤ -1 := by exact_mod_cast (show wind (x-y) ≤ -1 by omega)
    apply h.trans;unfold arc center;apply le_trans _ (neg_le_abs _)
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right a pi_pos.le]
  · simp [arc,center,e]
  · have a : (1:ℝ) ≤ wind (x-y) := by exact_mod_cast (show 1 ≤ wind (x-y) by omega)
    apply h.trans;unfold arc center;apply le_trans _ (le_abs_self _)
    linarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_right a pi_pos.le]
theorem arc_self (x : ℝ) : arc x x = 0 := by
  rw [arc_short (by simpa using pi_pos.le : |x-x| ≤ π),sub_self,abs_zero]
theorem arc_symm (x y : ℝ) : arc x y = arc y x := by
  have a (v w : ℝ) : arc v w ≤ arc w v := by
    have e := shortest (v-w) (-wind (w-v))
    rw [Int.cast_neg,show v-w + -(wind (w-v):ℝ)*(2*π) = -center (w-v) by unfold center;ring,abs_neg] at e
    exact e
  exact le_antisymm (a x y) (a y x)
theorem arc_tri (x y z : ℝ) : arc x z ≤ arc x y + arc y z := by
  have e := shortest (x-z) (wind (x-y)+wind (y-z))
  rw [Int.cast_add,show x-z+((wind (x-y):ℝ)+wind (y-z))*(2*π) =
    center (x-y)+center (y-z) by unfold center;ring] at e
  exact e.trans (abs_add_le _ _)
theorem arc_nn (x y : ℝ) : 0 ≤ arc x y := abs_nonneg _
theorem arc_lip (x y z : ℝ) : |arc x z - arc y z| ≤ arc x y := by
  rw [abs_le];constructor <;> linarith [arc_tri x y z,arc_tri y x z,arc_symm x y]

structure Profile (m : ℕ) (p M : ℝ) where
  many : 0 < m
  a : Fin m → ℝ
  b : Fin m → ℝ
  bn : ∀ i, 0 ≤ b i
  bo : ∀ i, b i ≤ 1
  A : ℝ → ℝ
  ap : ∀ x, p ≤ A x
  cap : ∀ x, A x ≤ M
  lip : ∀ x y, (1+π)*(A y-A x) ≤ M*arc x y

namespace Profile
variable {m : ℕ} {p M : ℝ} (P : Profile m p M)
def s (x : ℝ) (i : Fin m) := arc x (P.a i)
def U (x : ℝ) := P.A x * Ordered.raw P.b (P.s x)
def off (i j : Fin m) := arc (P.a i) (P.a j) + P.b j
def mu (i : Fin m) := mass (P.b i) (P.off i)
def index : Fin m := Classical.choose (exists_min_image univ P.mu ⟨⟨0,P.many⟩,mem_univ _⟩)
def rho := P.mu P.index
theorem least (i : Fin m) : P.rho ≤ P.mu i :=
  (Classical.choose_spec (exists_min_image univ P.mu ⟨⟨0,P.many⟩,mem_univ _⟩)).2 i (mem_univ _)
theorem off_nn (i j) : 0 ≤ P.off i j := add_nonneg (arc_nn _ _) (P.bn j)
theorem rho_nn : 0 ≤ P.rho := mul_nonneg (P.bn _) (prod_nonneg fun _ _ => sq_nonneg _)
theorem U_nn (pp : 0 < p) (x : ℝ) : 0 ≤ P.U x :=
  mul_nonneg (pp.le.trans (P.ap x)) (Ordered.raw_bounds P.bn P.bo
    (fun j => arc_nn x (P.a j)) (fun j => principal _)).1
end Profile
end DegreeLaw
