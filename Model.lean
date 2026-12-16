module

public import StripPhase

@[expose] public section

open Real Collision Ordered Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace DegreeLaw
def zoom (a r : ℝ) (z : ℂ) := (a:ℂ)+(r:ℂ)*z
theorem zoom_norm (a : ℝ) {r : ℝ} (pr : 0 < r) {z : ℂ} (le : ‖z‖ ≤ 1) :
    ‖zoom a r z - (a:ℂ)‖ ≤ r := by
  rw [zoom,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr]
  exact mul_le_of_le_one_right pr.le le
theorem zoom_der (a r : ℝ) (z : ℂ) : HasDerivAt (zoom a r) (r:ℂ) z := by
  have t := (((hasDerivAt_id' z).const_mul (r:ℂ)).const_add (a:ℂ))
  rw [mul_one] at t
  exact t
theorem zoom_real (a r x : ℝ) : zoom a r x = ((a+r*x:ℝ):ℂ) := by unfold zoom;push_cast;rfl
variable {m : ℕ} {p M w e L : ℝ} {P : Profile m p M}
namespace StripPhase
variable (F : StripPhase P w)
def normLog (a r V : ℝ) (z : ℂ) := -F.h (zoom a r z) / ((r*V:ℝ):ℂ)
theorem norm_der (a r V x : ℝ) (pr : 0 < r) (pv : 0 < V) :
    -(deriv (F.normLog a r V) (x:ℂ)).im * V = P.U (a+r*x) := by
  have v := F.real_der (a+r*x)
  rw [←zoom_real] at v
  have z := ((v.comp (x:ℂ) (zoom_der a r _)).neg.div_const ((r*V:ℝ):ℂ)).deriv
  unfold normLog
  rw [show (fun z => -F.h (zoom a r z) / ((r*V:ℝ):ℂ)) =
    (fun z => (-(F.h ∘ zoom a r)) z / ((r*V:ℝ):ℂ)) by rfl,z,Complex.div_ofReal_im]
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,
    Complex.I_re,one_mul,mul_zero,zero_add]
  field_simp
theorem analytic (a : ℝ) {r : ℝ} (pr : 0 < r) (le : r ≤ w) :
    DifferentiableOn ℂ (F.h ∘ zoom a r) (closedBall 0 1) := by
  intro z hz
  have u : ‖z‖ ≤ 1 := by simpa using hz
  exact ((F.der _ (near (zoom_norm a pr u) le)).comp z (zoom_der a r z)).differentiableAt.differentiableWithinAt
theorem normalized_escape (c : Constants m p M e L) (i : Fin m) {R : ℝ}
    (pr : 0 < R) (bi : P.b i ≤ R) (tiny : 32*L*R ≤ min w 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 0 < z.im ∧
      8*L*mass R (P.off i) < (F.h (zoom (P.a i) (8*L*R) z)).re := by
  have lp : 0 < L := by linarith [c.pl]
  have lt : 8*L*R ≤ w := by linarith [tiny.trans (min_le_left _ _),mul_pos lp pr]
  have pi : 2 ≤ π := by
    have := Real.sin_le (x:=π/2) (by positivity)
    rw [Real.sin_pi_div_two] at this;linarith
  have small : 2*L*R ≤ π := by linarith [tiny.trans (min_le_right _ _),mul_pos lp pr]
  let S := P.samples i c.pl pr bi small
  let V := volume (P.factors i R)
  have pv : 0 < V := prod_pos (fun j _ => pow_pos (S.pu j) 2)
  let r := 8*L*R
  have rpos : 0 < r := by unfold r;positivity
  let G := F.normLog (P.a i) r V
  have an : DiffContOnCl ℂ G (ball 0 1) :=
    ((F.analytic (P.a i) rpos lt).neg.div_const ((r*V:ℝ):ℂ)).diffContOnCl_ball (Set.Subset.refl _)
  have sym (z : ℂ) (hz : ‖z‖ = 1) : (G (conj z)).re = -(G z).re := by
    have a := F.refl _ (near (zoom_norm (P.a i) rpos hz.le) lt)
    have id : zoom (P.a i) r (conj z) = conj (zoom (P.a i) r z) := by simp [zoom]
    unfold G normLog
    rw [id,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.neg_re,Complex.neg_re,a]
    ring
  have org : -(deriv G 0).im ≤ M := by
    have u := F.norm_der (P.a i) r V 0 rpos pv
    rw [Complex.ofReal_zero,mul_zero,add_zero] at u
    exact le_of_mul_le_mul_right (u.trans_le (P.origin c.pp i pr.le)) pv
  have hit (k) : p*S.raw k ≤ -(deriv G (S.x k:ℂ)).im * volume S.u := by
    have eq : P.a i+r*S.x k = P.point i L R k := by
      change P.a i + r * (Profile.shift L R k / r) = P.a i + Profile.shift L R k
      field_simp
    have u := F.norm_der (P.a i) r V (S.x k) rpos pv
    rw [eq] at u
    have nn := (raw_bounds P.bn P.bo (s:=P.s (P.point i L R k)) (fun _ => arc_nn _ _) (fun _ => principal _)).1
    exact (mul_le_mul_of_nonneg_right (P.ap _) nn).trans_eq u.symm
  obtain ⟨z,hz,im,bad⟩ := S.escape_from_samples G c.pp an sym org hit c.big
  refine ⟨z,hz,im,?_⟩
  unfold G normLog at bad
  rw [Complex.div_ofReal_re,Complex.neg_re,div_lt_iff₀ (mul_pos rpos pv)] at bad
  change 8*L*(R*V) < (F.h (zoom (P.a i) r z)).re
  unfold r at *
  linarith only [bad]
end StripPhase
end DegreeLaw
