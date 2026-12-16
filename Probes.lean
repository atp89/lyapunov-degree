module

public import CircleLaw

@[expose] public section

open Real Collision Ordered Finset
noncomputable section
namespace DegreeLaw.Profile
variable {m : ℕ} {p M : ℝ} (P : Profile m p M)
def factors (i : Fin m) (R : ℝ) (j : Fin m) := R+P.off i j
theorem origin (pp : 0 < p) (i : Fin m) {R : ℝ} (pr : 0 ≤ R) :
    P.U (P.a i) ≤ M*volume (P.factors i R) := by
  obtain ⟨nn,up,_⟩ := raw_bounds P.bn P.bo (s:=P.s (P.a i))
    (fun _ => arc_nn _ _) (fun _ => principal _)
  apply mul_le_mul (P.cap _) (up.trans _) nn (pp.le.trans ((P.ap 0).trans (P.cap 0)))
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => pow_le_pow_left₀
    (add_nonneg (P.bn j) (arc_nn _ _)) (by unfold factors off;linarith) 2)
def step (L R : ℝ) := L*R/(m:ℝ)
def shift (L R : ℝ) (k : Fin (m+1)) := L*R + k.val*step (m:=m) L R
theorem span (hm : 0 < m) {L R : ℝ} (pl : 1 ≤ L) (pr : 0 < R) (k : Fin (m+1)) :
    L*R ≤ shift L R k ∧ shift L R k ≤ 2*L*R := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have lp : 0 < L := by linarith
  have u : (k.val:ℝ) ≤ m := by exact_mod_cast (show k.val ≤ m by omega)
  unfold shift step
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have eq : (m:ℝ)*(L*R/m) = L*R := by field_simp
    linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ L*R/m by positivity),eq]
theorem spacing {L R : ℝ} (pl : 1 ≤ L) (pr : 0 < R) (k l : Fin (m+1)) (ne : k ≠ l) :
    step (m:=m) L R ≤ |shift L R k - shift L R l| := by
  have lp : 0 < L := by linarith
  have s : 0 ≤ step (m:=m) L R := by unfold step;positivity
  unfold shift
  rcases lt_or_gt_of_ne ne with a|a
  · have h : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show k.val+1 ≤ l.val by omega)
    apply le_trans _ (neg_le_abs _);linarith only [mul_le_mul_of_nonneg_right h s]
  · have h : (l.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show l.val+1 ≤ k.val by omega)
    apply le_trans _ (le_abs_self _);linarith only [mul_le_mul_of_nonneg_right h s]
def point (i : Fin m) (L R : ℝ) (k : Fin (m+1)) := P.a i + shift L R k
theorem dist_point (i : Fin m) {L R : ℝ} (pl : 1 ≤ L) (pr : 0 < R)
    (tiny : 2*L*R ≤ π) (k : Fin (m+1)) : P.s (P.point i L R k) i = shift L R k := by
  have u := span P.many pl pr k
  have n : 0 ≤ shift L R k := (mul_nonneg (by linarith) pr.le).trans u.1
  unfold point s
  rw [arc_short (by rw [add_sub_cancel_left,abs_of_nonneg n];exact u.2.trans tiny),
    add_sub_cancel_left,abs_of_nonneg n]
def samples (i : Fin m) {L R : ℝ} (pl : 1 ≤ L) (pr : 0 < R)
    (bi : P.b i ≤ R) (tiny : 2*L*R ≤ π) : Samples m where
  i := i
  b := P.b
  u := P.factors i R
  s := fun k => P.s (P.point i L R k)
  x := fun k => shift L R k / (8*L*R)
  R := R
  L := L
  v := step (m:=m) L R / 2
  c := 1+6*m
  pL := pl
  pc := by have : (0:ℝ) ≤ 6*m := by positivity
           linarith
  pu := fun j => add_pos_of_pos_of_nonneg pr (P.off_nn i j)
  bn := P.bn
  bo := P.bo
  sn := fun _ _ => arc_nn _ _
  sp := fun _ _ => principal _
  side := by
    intro k
    have lp : 0 < L := by linarith
    have a := span P.many pl pr k
    rw [abs_div,abs_of_pos (show 0 < 8*L*R by positivity),
      abs_of_nonneg ((mul_pos lp pr).le.trans a.1),div_le_iff₀ (by positivity)]
    linarith
  short := by unfold factors off;rw [arc_self];linarith
  long := by
    intro k
    rw [P.dist_point i pl pr tiny k]
    linarith [P.bn i,(span P.many pl pr k).1]
  tri := by
    intro k j
    have u := P.dist_point i pl pr tiny k
    unfold factors off s at *
    linarith [arc_tri (P.a i) (P.point i L R k) (P.a j),arc_symm (P.a i) (P.point i L R k),
      (span P.many pl pr k).2,mul_le_mul_of_nonneg_right pl pr.le]
  size := by
    have pm : 0 < (m:ℝ) := by exact_mod_cast P.many
    unfold step;apply le_of_eq;field_simp;ring
  sep := by
    intro k l ne j
    have a := span P.many pl pr k
    have b := span P.many pl pr l
    have lp : 0 < L := by linarith
    have eq : arc (P.point i L R k) (P.point i L R l) = |shift L R k - shift L R l| := by
      unfold point
      rw [arc_short (by rw [add_sub_add_left_eq_sub,abs_le];constructor <;> linarith [mul_pos lp pr]),
        add_sub_add_left_eq_sub]
    unfold s
    linarith [arc_tri (P.point i L R k) (P.a j) (P.point i L R l),
      arc_symm (P.point i L R l) (P.a j),P.bn j,spacing pl pr k l ne]
end DegreeLaw.Profile
