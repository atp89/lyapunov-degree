module

public import Model

@[expose] public section

open Real Collision Metric
noncomputable section
namespace DegreeLaw
variable {m : ℕ} {p M w e L d : ℝ} {P : Profile m p M}
variable {G : ℝ → ℝ}
structure Basis (P : Profile m p M) (w d : ℝ) (G : ℝ → ℝ) extends StripPhase P w where
  Q : ℝ → ℝ
  W : ℂ → ℂ
  wt : Weight G d 2 Q W
  identity : ∀ t : ℝ, Complex.exp (h ((2*t:ℝ):ℂ)) = phase 2 Q W t
namespace Basis
variable (F : Basis P w d G)
theorem power (n : ℕ) (t : ℝ) :
    phase (2*n) (F.Q^n) (F.W^n) t = (phase 2 F.Q F.W t)^n := by
  simp only [phase,Pi.pow_apply,Complex.ofReal_pow,mul_pow,pow_mul]
theorem weight (n : ℕ) : Weight G d (2*n) (F.Q^n) (F.W^n) := by
  refine ⟨fun t => pow_pos (F.wt.pos t) _,fun t => congrArg (fun x : ℝ => x^n)
    (F.wt.period t),?_,⟨F.wt.disk.1.pow _,F.wt.disk.2.pow _⟩,?_⟩
  · intro t
    have a := (F.wt.der t).pow n
    rw [Pi.pow_apply]
    convert a using 1
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one];push_cast;ring
  · intro t;rw [F.power,norm_pow,F.wt.unit,one_pow]
def K (m : ℕ) (M L : ℝ) := 32*L*StripPhase.bound m M L
theorem patch (c : Constants m p M e L) (n : ℕ) (hn : 0 < n) {R : ℝ}
    (pr : 0 < R) (bi : P.b P.index ≤ R) (tiny : 32*L*R ≤ min w 1)
    (eq : (n:ℝ)*mass R (P.off P.index) = max 1 (n*P.rho)) :
    Nonempty (Patch (phase (2*n) (F.Q^n) (F.W^n)) (K m M L) 0 (n*P.rho)) := by
  let a := P.a P.index
  let r := 32*L*R
  let J := F.toStripPhase
  have lp : 0 < L := by linarith [c.pl]
  have lr : 0 < r := by unfold r;positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have pm := c.pm
  have kp : 0 < K m M L := by unfold K StripPhase.bound;positivity
  obtain ⟨z,hz,im,bad⟩ := J.normalized_escape c P.index pr bi tiny
  let pt := z/((4:ℝ):ℂ)
  have near : ‖pt‖ ≤ 1/4 := by
    unfold pt;rw [norm_div,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  have above : 0 < pt.im := by unfold pt;rw [Complex.div_ofReal_im];positivity
  let f := fun u : ℂ => (n:ℂ)*F.h (zoom a r u)
  refine ⟨⟨a/2,r/2,by positivity,f,pt,?_,?_,?_,near,above,?_⟩⟩
  · have an := J.analytic a lr (tiny.trans (min_le_left _ _))
    apply DifferentiableOn.diffContOnCl
    apply (an.const_mul (n:ℂ)).mono
    exact closure_minimal (fun x hx => mem_closedBall_iff_norm.mpr
      (by rw [sub_zero];exact (show ‖x‖ < 1 from hx.1).le)) isClosed_closedBall
  · intro t _
    unfold f
    rw [Complex.exp_nat_mul,F.power,←F.identity,zoom_real,show 2*(a/2+r/2*t)=a+r*t by ring]
  · intro u hu _
    have v := J.growth_cap c P.index pr tiny _ (zoom_norm a lr hu.le)
    have cap : (n:ℝ)*mass R (P.off P.index) ≤ 1+n*P.rho := by
      rw [eq];exact max_le (le_add_of_nonneg_right (mul_nonneg np.le P.rho_nn)) (le_add_of_nonneg_left zero_le_one)
    unfold f
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    change (J.h (zoom a r u)).re ≤ K m M L*_ at v
    change (n:ℝ)*(J.h _).re ≤ _
    linarith only [mul_le_mul_of_nonneg_left v np.le,mul_le_mul_of_nonneg_left cap kp.le]
  · have u : zoom a r pt = zoom (P.a P.index) (8*L*R) z := by
      unfold zoom a r pt;push_cast;ring
    unfold f
    rw [u,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,neg_zero,Real.exp_zero]
    have v : 1 ≤ (n:ℝ)*mass R (P.off P.index) := by rw [eq];exact le_max_left _ _
    have g : 1 ≤ 8*L*((n:ℝ)*mass R (P.off P.index)) :=
      one_le_mul_of_one_le_of_one_le (by linarith [c.pl]) v
    change _ ≤ (n:ℝ)*(J.h _).re
    linarith only [g,mul_lt_mul_of_pos_left bad np]
end Basis
end DegreeLaw
