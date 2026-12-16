module

public import Projection

@[expose] public section

open Real Balanced Finset MeasureTheory
noncomputable section
namespace OneWindow
variable {ι : Type} [Fintype ι] (g : Geometry ι)
def H (t : ℝ) := density g.r (g.d t)
def weight (K t : ℝ) := K*g.D t*H g t/g.Y t
theorem posD (t) : 0 < g.D t := (g.circ _).pos.trans_le ((g.circ _).le t)
theorem posY (t) : 0 < g.Y t := (g.ap t _).trans_le (g.closest t)
theorem posH (t) : 0 < H g t := by
  haveI : Nonempty ι := ⟨g.j t⟩
  apply sum_pos _ univ_nonempty
  intro i _
  exact div_pos (g.circ i).pos (sq_pos_of_pos ((g.circ i).pos.trans_le ((g.circ i).le t)))
theorem cap (t) : g.D t*H g t ≤ Fintype.card ι := by
  unfold H density
  rw [mul_sum]
  have u (i : ι) : g.D t*(g.r i/g.d t i^2) ≤ 1 := by
    have d := (g.circ i).pos.trans_le ((g.circ i).le t)
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,sq]
    exact mul_le_mul (g.near t i) ((g.circ i).le t) (g.circ i).pos.le d.le
  simpa using sum_le_sum (s:=univ) (fun i _ => u i)
theorem incline {T : ℝ} (t) (floor : ∀ i, T ≤ g.mass i) :
    T*g.D t ≤ g.Y t*g.r (g.j t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (g.closest t) (g.circ _).pos.le)
  have f := mul_le_mul_of_nonneg_right (floor (g.j t)) (posD g t).le
  unfold Geometry.mass Geometry.D at f
  unfold Geometry.D Geometry.A
  linarith only [f]
theorem above {T : ℝ} (t) (floor : ∀ i, T ≤ g.mass i) : T ≤ g.Y t := by
  apply le_of_mul_le_mul_right _ (posD g t)
  exact (incline g t floor).trans (mul_le_mul_of_nonneg_left ((g.circ _).le t) (posY g t).le)
theorem density_le (t) : g.r (g.j t) ≤ g.D t^2*H g t := by
  have u : g.r (g.j t)/g.D t^2 ≤ H g t :=
    single_le_sum (f:=fun i => g.r i/(g.d t i)^2)
      (fun i _ => div_nonneg (g.circ i).pos.le (sq_nonneg _)) (mem_univ _)
  rw [mul_comm]
  exact (div_le_iff₀ (sq_pos_of_pos (posD g t))).mp u
theorem sandwich {K T : ℝ} (pk : 0 < K) (kt : K ≤ T) (floor : ∀ i, T ≤ g.mass i) (t) :
    0 < weight g K t ∧ weight g K t ≤ Fintype.card ι ∧
    1 ≤ weight g K t*(g.Y t/K)^2 ∧ g.Y t*weight g K t = K*g.D t*H g t := by
  have d := posD g t
  have y := posY g t
  have h := posH g t
  have l := kt.trans (above g t floor)
  unfold weight
  refine ⟨by positivity,?_,?_,by field_simp⟩
  · rw [div_le_iff₀ y]
    nlinarith only [mul_le_mul_of_nonneg_left (cap g t) pk.le,
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
  · have b := (mul_le_mul_of_nonneg_right kt d.le).trans ((incline g t floor).trans
      (mul_le_mul_of_nonneg_left (density_le g t) y.le))
    field_simp
    apply le_of_mul_le_mul_right _ d
    linarith only [b]

/-- Retain the self factor to gain a third power of the nearest distance. -/
theorem cubic {T : ℝ} (diag : ∀ i, g.a i i = 0) (t) (floor : ∀ i, T ≤ g.mass i) :
    T*(g.D t/g.r (g.j t))^3 ≤ g.Y t := by
  classical
  let j := g.j t
  let R := g.r j
  let S := g.D t
  have pr : 0 < R := (g.circ j).pos
  have ps : 0 < S := posD g t
  let A (i : ι) := (g.r j+g.a j i+g.b i)^2
  let B (i : ι) := 4*g.d t i^2
  have self : A j*(S/R)^2 ≤ B j := by
    unfold A B
    rw [diag,add_zero,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have u := pow_le_pow_left₀ (add_nonneg pr.le (g.bn j))
      (add_le_add (le_refl R) (g.br j)) 2
    change (R+g.b j)^2*S^2 ≤ 4*S^2*R^2
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg S)]
  have oth : ∏ i ∈ univ.erase j, A i ≤ ∏ i ∈ univ.erase j, B i := by
    apply prod_le_prod₀ (fun i _ => sq_nonneg _)
    intro i _
    unfold A B
    rw [show (4:ℝ)*g.d t i^2 = (2*g.d t i)^2 by ring]
    apply pow_le_pow_left₀ (by linarith [(g.circ j).pos,g.nn j i,g.bn i])
    have e : g.d t j ≤ g.d t i := g.near t i
    linarith [g.tri t j i,g.br i]
  have fp : g.F j*(S/R)^2 ≤ 4^Fintype.card ι * ∏ i, g.d t i^2 := by
    have e : ∏ i, B i = 4^Fintype.card ι * ∏ i, g.d t i^2 := by
      simp only [B,prod_mul_distrib,prod_const,card_univ]
    rw [←e]
    change (∏ i, A i)*(S/R)^2 ≤ ∏ i, B i
    rw [←mul_prod_erase _ A (mem_univ j),←mul_prod_erase _ B (mem_univ j),mul_right_comm]
    exact mul_le_mul self oth (prod_nonneg fun i _ => sq_nonneg _) (by unfold B;positivity)
  change T*(S/R)^3 ≤ g.n*S*(4^Fintype.card ι * ∏ i, g.d t i^2)
  apply (mul_le_mul_of_nonneg_right (floor j) (by positivity : 0 ≤ (S/R)^3)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left fp (mul_pos g.pn ps).le)
  change g.n*R*g.F j*(S/R)^3 ≤ _
  exact le_of_eq (by field_simp)
end OneWindow
