module

public import PlacedLaw
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

open Real Collision Metric Finset DegreeLaw
noncomputable section
namespace Soft
def clearance (m : ℕ) := 1/(4*((m:ℝ)+1))
theorem clearancePos (m : ℕ) : 0 < clearance m := by unfold clearance;positivity
theorem clearanceCap (m : ℕ) : clearance m ≤ 1/4 := by
  unfold clearance
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) m)])
variable {m : ℕ}
def testAngle (i : Fin (m+1)) : ℝ := i.val/((m:ℝ)+1)
theorem separated {i j : Fin (m+1)} (lt : i < j) :
    2*clearance m < arc (testAngle i) (testAngle j) := by
  have pm : 0 < (m:ℝ)+1 := by positivity
  have cmp : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
  have last : (j.val:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have left : 0 ≤ testAngle i := by unfold testAngle;positivity
  have right : testAngle j ≤ 1 := (div_le_one pm).mpr (by linarith)
  have step : 2*clearance m < testAngle j - testAngle i := by
    unfold clearance testAngle
    field_simp;linarith
  have ne : testAngle i - testAngle j ≤ 0 := by linarith [clearancePos m]
  have pi : 2 ≤ π := by
    have := Real.sin_le (x:=π/2) (by positivity)
    rw [Real.sin_pi_div_two] at this;linarith
  rw [arc_short (by rw [abs_of_nonpos ne];linarith),abs_of_nonpos ne];linarith
theorem seam (a : Fin m → ℝ) : ∃ t : ℝ, ∀ i, clearance m ≤ arc (a i) t := by
  by_contra! h
  choose f hf using fun i : Fin (m+1) => h (testAngle i)
  have far (i j) (lt : i < j) (eq : f i=f j) : False := by
    have v := arc_tri (testAngle i) (a (f i)) (testAngle j)
    rw [arc_symm (testAngle i) (a (f i)),eq] at v
    have hi := hf i;rw [eq] at hi
    linarith [separated lt,hf j]
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt|s|gt
    · exact (far i j lt eq).elim
    · exact s
    · exact (far j i gt eq.symm).elim
  have b := Fintype.card_le_of_injective f inj
  simp at b
def shifted (a t : ℝ) := DegreeLaw.center (a-t-π)+t+π
theorem sameSite (a t : ℝ) : arc (shifted a t) a = 0 := by
  have v := shortest (shifted a t-a) (-wind (a-t-π))
  rw [Int.cast_neg,show shifted a t-a + -(wind (a-t-π):ℝ)*(2*π)=0 by
    unfold shifted DegreeLaw.center;ring,abs_zero] at v
  exact v.antisymm (arc_nn _ _)
theorem shiftedBound (a t g : ℝ) (h : g ≤ arc a t) : t+g ≤ shifted a t ∧ shifted a t ≤ t+2*π-g := by
  have z := (arc_lip (shifted a t) a t)
  rw [sameSite,abs_nonpos_iff,sub_eq_zero] at z
  have l := arc_le (shifted a t) t
  have u := arc_le (shifted a t-2*π) t
  rw [←show arc (shifted a t) t=arc (shifted a t-2*π) t by
    simpa only [sub_add_cancel] using distancePeriod (shifted a t-2*π) t] at u
  have pn : t ≤ shifted a t ∧ shifted a t ≤ t+2*π := by
    unfold shifted;constructor <;> linarith [abs_le.mp (principal (a-t-π))]
  rw [abs_of_nonneg (by linarith : 0 ≤ shifted a t-t)] at l
  rw [abs_of_nonpos (by linarith : shifted a t-2*π-t ≤ 0)] at u
  constructor <;> linarith
theorem metricOrder {x y : ℝ} (ord : x ≤ y) (span : y-x ≤ 2*π) :
    arc x y = min (y-x) (2*π-(y-x)) := by
  rw [arc_symm]
  by_cases sm : y-x ≤ π
  · rw [arc_short (by rw [abs_of_nonneg (sub_nonneg.mpr ord)];exact sm),
      abs_of_nonneg (sub_nonneg.mpr ord),min_eq_left (by linarith)]
  · have eq : arc y x = arc (y-2*π) x := by simpa only [sub_add_cancel] using distancePeriod (y-2*π) x
    rw [eq,arc_short (by rw [abs_le];constructor <;> linarith [pi_pos]),
        abs_of_nonpos (by linarith),min_eq_right (by linarith)]
    ring
end Soft
