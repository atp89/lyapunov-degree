module

public import FieldFormula
public import SeedLaw

@[expose] public section

open Real Collision Metric Finset DegreeLaw
noncomputable section
namespace Soft
variable {m : ℕ} {p M w K gap q e l γ d : ℝ} {n : ℕ} {P : Profile m p M} {Y : ℂ → ℂ}
def Sites.seed (u : Sites P K n) (t : Tune m p M w gap q l e) (F : Match P w Y)
    (place : Placement P gap) (b : ∀ i,u.h i ≤ q^m*q*gap) (pg : 0 ≤ γ) (d : ℝ) :
    Seed m (angular Y d) n d P.rho p q l e (capM M w) (subsidy m l q) K γ := by
  let k := spend n K P.rho l γ
  have dk : Disk Y := by
    intro z hz
    exact (F.analytic z (closedBall_subset_closedBall (Real.one_le_exp_iff.mpr t.pw.le) hz)).differentiableAt
  have nar := u.smallRadius t b
  have site (s i) : u.g.d s i = u.g.r i + DegreeLaw.arc s (P.a i) := rfl
  have lh (i) : u.h i ≤ u.g.r i := le_max_left _ _
  exact {
    g := u.g
    nEq := rfl
    U := u.speed Y q l γ
    Y := modY P.a u.h u.r q k n Y
    ordered := u.orderedData t F place b pg
    massK := rfl
    massR := rfl
    massG := rfl
    maxM := le_rfl
    narrow := nar
    masses := u.masses
    localU := fieldLocal F q k n site (fun i => (u.ph i).le) lh nar t.strip t.poles
    disk := modDisk P.a u.h u.r q k n u.rp dk
    speed := fieldValue u.rp dk q k n
    tax := k*charge q m
    gain := fun x => k*gains P.a u.h u.r q (2*x)
    drift := fun x => by
      rw [(coordinates P.a u.h u.r q k n u.rp dk (2*x)).2]
      unfold dv angular;ring
    fund := fun x => funded (fun i => (u.ph i).le) lh site t.pq t.oq t.pl u.pk (2*x) }
theorem chooseSites (P : Profile m p M) (pk : 1 ≤ K) (pn : K ≤ n)
    {R : ℝ} (pr : 0 < R) (high : K/R^(2*m+1) ≤ n) :
    ∃ u : Sites P K n, ∀ i,u.h i ≤ R := by
  have kp := zero_lt_one.trans_le pk
  have np := kp.trans_le pn
  have a : ∀ i, ∃ h, 0 < h ∧ mass h (P.off i) = K/n :=
    fun i => (radius_exists (P.off_nn i) (div_pos kp np) ((div_le_one np).mpr pn)).exists
  choose h ph eq using a
  refine ⟨⟨h,np,pk,ph,eq⟩,?_⟩
  intro i
  change h i ≤ R
  by_contra! gt
  have v := mass_floor (P.off_nn i) (ph i).le
  rw [eq] at v
  have b := (div_le_iff₀ (pow_pos pr (2*m+1))).mp high
  have u : K/n ≤ R^(2*m+1) := (div_le_iff₀ np).mpr (by rwa [mul_comm])
  exact (not_lt_of_ge (v.trans u)) (pow_lt_pow_left₀ gt pr.le (by omega))
theorem enough (P : Profile m p M) (s : P.rho ≤ 1) (pd : 0 < d) (dd : d ≤ 1)
    {B : ℝ} (bp : 0 < B) : B ≤ (target P.rho d B:ℝ) := by
  have t := Collision.base P.rho_nn pd
  have nh := P.rho_nn
  have a : 0 < Collision.scale P.rho d := pos_of_mul_pos_left (zero_lt_one.trans_le t) (by linarith : 0 ≤ d+P.rho)
  have f : 1 ≤ 2*Collision.scale P.rho d := t.trans (by nlinarith)
  exact (show B ≤ 2*B*Collision.scale P.rho d by nlinarith).trans (Nat.le_ceil _)
end Soft
