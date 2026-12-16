module

public import MassLaw

@[expose] public section

open Real Collision Metric Finset
noncomputable section
namespace DegreeLaw.Pair
def normA (a b : ℝ) := 1+(1-b)^4+4*(1-b)^2*cos a^2
def lin (a b : ℝ) := -4*(1+(1-b)^2)*(1-b)*cos a/normA a b
def quad (a b : ℝ) := (1-b)^2/normA a b
def Y (a b : ℝ) (z : ℂ) := (lin a b:ℂ)*z+(quad a b:ℂ)*z^2
def drift (a b d t : ℝ) := -lin a b*sin (2*t)-2*quad a b*sin (4*t)-d
theorem norm_ge (a b : ℝ) : 1 ≤ normA a b := by
  unfold normA
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
theorem norm_pos (a b : ℝ) : 0 < normA a b := zero_lt_one.trans_le (norm_ge a b)
variable (a b : ℝ) (bn : 0 ≤ b) (bo : b ≤ 1)
def sites (a b : ℝ) (bn : 0 ≤ b) (bo : b ≤ 1) : Profile 2 (1/6) 1 where
  many := by decide
  a := fun i => if i.val = 0 then a else -a
  b := fun _ => b
  bn := fun _ => bn
  bo := fun _ => bo
  A := fun _ => 1/normA a b
  ap := by
    intro x
    apply one_div_le_one_div_of_le (norm_pos _ _)
    have h : (1-b)^4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have k : (1-b)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold normA
    nlinarith [mul_le_mul k (show cos a^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq a])
      (sq_nonneg _) zero_le_one]
  cap := fun _ => (div_le_iff₀ (norm_pos _ _)).mpr (by simpa using norm_ge a b)
  lip := fun x y => by simpa using arc_nn x y
theorem prod_cos (x : ℝ) : cos (x-a)*cos (x+a) = cos x^2+cos a^2-1 := by
  rw [cos_sub,cos_add,show ∀ u v : ℝ, (u+v)*(u-v)=u^2-v^2 by intros;ring,mul_pow,mul_pow,
    show sin x^2 = 1-cos x^2 by linarith [sin_sq_add_cos_sq x],
    show sin a^2 = 1-cos a^2 by linarith [sin_sq_add_cos_sq a]]
  ring
theorem one_factor (x y : ℝ) :
    Ordered.base b (arc x y) = 1+(1-b)^2-2*(1-b)*cos (x-y) := by
  unfold Ordered.base arc center
  rw [cos_abs,Real.cos_add_int_mul_two_pi];ring
theorem formula (x : ℝ) :
    (sites a b bn bo).U x = 1+(lin a b*cos x+2*quad a b*cos (2*x)) := by
  simp only [Profile.U,Ordered.raw,Fin.prod_univ_two,Profile.s,sites,Fin.val_zero,
    Fin.val_one,ite_true,one_ne_zero,ite_false,one_factor,sub_neg_eq_add]
  have np := norm_pos a b
  have sm : cos (x-a)+cos (x+a) = 2*cos x*cos a := by rw [cos_sub,cos_add];ring
  unfold lin quad
  field_simp
  rw [cos_two_mul]
  unfold normA
  linear_combination 4*(1-b)^2*prod_cos a x - 2*(1-b)*(1+(1-b)^2)*sm

theorem symbol (x : ℝ) :
    D (Y a b) x = (lin a b:ℂ)*mode x+2*(quad a b:ℂ)*mode ((2*x:ℝ):ℂ) := by
  have u := ((hasDerivAt_id' (mode x)).const_mul (lin a b:ℂ)).add
    (((hasDerivAt_id' (mode x)).pow 2).const_mul (quad a b:ℂ))
  unfold D
  change HasDerivAt (Y a b) _ (mode x) at u
  rw [u.deriv,circle_mode]
  unfold circle mode
  norm_num;ring
theorem components (x : ℝ) :
    (D (Y a b) x).re = lin a b*cos x+2*quad a b*cos (2*x) ∧
    (D (Y a b) x).im = lin a b*sin x+2*quad a b*sin (2*x) := by
  rw [symbol]
  simp only [mode,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat]
  constructor <;> ring
theorem angular_eq (d : ℝ) : angular (Y a b) d = drift a b d := by
  funext t
  rw [angular,(components a b (2*t)).2,drift,show 2*(2*t)=4*t by ring];ring
def matching (a b : ℝ) (bn : 0 ≤ b) (bo : b ≤ 1) : Match (sites a b bn bo) 1 (Y a b) where
  analytic := by
    have h : DifferentiableOn ℂ (Y a b) Set.univ := by unfold Y;fun_prop
    exact fun z _ => h.analyticOnNhd isOpen_univ z trivial
  Z := fun _ => ((1/normA a b:ℝ):ℂ)
  realZ := fun _ => rfl
  cap := by
    intro z _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (norm_pos a b))]
    exact (sites a b bn bo).cap 0
  hol := fun _ _ => differentiableAt_const _
  law := fun x => by rw [formula,(components a b x).1]

def size (a b : ℝ) := 4*b^3*(2*b+arc a (-a))^2
theorem exact_size : (sites a b bn bo).rho = size a b := by
  let P := sites a b bn bo
  have v (i : Fin 2) : P.mu i = size a b := by
    fin_cases i <;>
      norm_num [Profile.mu,Profile.off,mass,Fin.prod_univ_two,P,sites,size,arc_self] <;>
      try rw [arc_symm (-a) a]
    all_goals ring
  exact v P.index

theorem uniform :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ a b : ℝ, 0 ≤ b → b ≤ 1 → size a b ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, Cert (drift a b d) j → scale (size a b) d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := proxy_law 2 (by norm_num : (0:ℝ)<1/6) zero_lt_one zero_lt_one
  refine ⟨B,τ,hb,pt,?_⟩
  intro a b bn bo sm d hd j h
  have f := v _ _ (matching a b bn bo)
  simp only [exact_size,angular_eq] at f
  exact f sm d hd j h

theorem coincident :
    ∃ B τ : ℝ, 1 ≤ B ∧ 0 < τ ∧
    ∀ b : ℝ, 0 ≤ b → b ≤ 1 → 16*b^5 ≤ τ →
    ∀ d : ℝ, 0 < d → ∀ j, Cert (drift 0 b d) j → scale (16*b^5) d ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := uniform
  refine ⟨B,τ,hb,pt,?_⟩
  intro b
  rw [show 16*b^5 = size 0 b by unfold size;rw [neg_zero,arc_self];ring]
  exact v 0 b
theorem no_lift :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a d : ℝ, 0 < d → ∀ j, Cert (drift a 0 d) j → d⁻¹ ≤ B*j := by
  obtain ⟨B,τ,hb,pt,v⟩ := uniform
  refine ⟨B,hb,?_⟩
  intro a d hd j h
  simpa [size,scale] using v a 0 le_rfl zero_le_one (by simpa [size] using pt.le) d hd j h
end DegreeLaw.Pair
