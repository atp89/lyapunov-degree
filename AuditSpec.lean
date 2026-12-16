module

public import QuinticApplication

@[expose] public section

open Real Finset DegreeLaw
noncomputable section
namespace AuditSpec
set_option maxHeartbeats 800000
def layer (c : ℕ → ℝ) (j : ℕ) (x y : ℝ) :=
  ∑ i ∈ range (j+1), c i*x^i*y^(j-i)
def evalAt (c : ℕ → ℕ → ℝ) (d : ℕ) (x y : ℝ) :=
  ∑ j ∈ range (d+1), layer (c j) j x y
def strict (F H : ℝ → ℝ → ℝ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ c : ℕ → ℕ → ℝ, evalAt c d 0 0 = 0 ∧
  (∃ x y, layer (c d) d x y ≠ 0) ∧
  ∀ x y, (x ≠ 0 ∨ y ≠ 0) → 0 < evalAt c d x y ∧
    ∃ a : ℝ, a < 0 ∧ HasDerivAt (fun t => evalAt c d (x+t*F x y) (y+t*H x y)) a 0
theorem binary (c : ℕ → ℝ) (j : ℕ) : Cubic.Binary j (layer c j) := by
  suffices ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ j) →
      Cubic.Binary j (fun x y => ∑ i ∈ s, c i*x^i*y^(j-i)) by
    exact this _ (by intro i hi; exact Nat.le_of_lt_succ (mem_range.mp hi))
  intro s
  induction s using Finset.induction_on with
  | empty => intro; simpa using Cubic.Binary.zero j
  | @insert i s hi ih =>
    intro h
    have le := h i (mem_insert_self i s)
    have ht := Cubic.Binary.term (c i) i (j-i)
    rw [Nat.add_sub_of_le le] at ht
    simpa only [sum_insert hi] using ht.add (ih fun k hk => h k (mem_insert_of_mem hk))
theorem away (x y : ℝ) : 0 < x^2+y^2 ↔ x ≠ 0 ∨ y ≠ 0 := by
  constructor
  · intro h; by_contra! p; rw [p.1,p.2] at h; norm_num at h
  · rintro (h|h) <;> positivity
theorem equivalence (F H : FieldFn) (d : ℕ) : PolynomialCert F H d ↔ strict F H d := by
  constructor
  · rintro ⟨pd,u,hu,zero,⟨x,y,ne⟩,cert⟩
    have ex : ∀ j, ∃ c, j ≤ d → ∀ x y, u j x y = layer c j x y := by
      intro j
      by_cases hj : j ≤ d
      · obtain ⟨c,hc⟩ := Collision.binary_sum (hu j hj)
        exact ⟨c,fun _ => hc⟩
      · exact ⟨fun _ => 0,fun h => (hj h).elim⟩
    choose c hc using ex
    have e : Cubic.value d u = evalAt c d := by
      funext s t
      exact sum_congr rfl fun j hj => hc j (Nat.le_of_lt_succ (mem_range.mp hj)) s t
    rw [e] at zero cert
    rw [hc d le_rfl] at ne
    refine ⟨pd,c,zero,⟨x,y,ne⟩,?_⟩
    intro s t h
    obtain ⟨pos,neg⟩ := cert s t ((away s t).mpr h)
    exact ⟨pos,_,neg,(differentiableAt_of_deriv_ne_zero neg.ne).hasDerivAt⟩
  · rintro ⟨pd,c,zero,ne,cert⟩
    refine ⟨pd,fun j => layer (c j) j,fun j _ => binary _ _,zero,ne,?_⟩
    intro x y h
    obtain ⟨pos,a,neg,der⟩ := cert x y ((away x y).mp h)
    exact ⟨pos,der.deriv.trans_lt neg⟩

def kin (F H : FieldFn) (G : ℝ → ℝ) :=
  ∀ t r : ℝ, 0 < r →
    let x := r*cos t
    let y := r*sin t
    0 < x*H x y-y*F x y ∧ x*F x y+y*H x y=G t*(x*H x y-y*F x y)
theorem rotation (F H : FieldFn) (G : ℝ → ℝ) : Rotates F H G ↔ kin F H G := by
  constructor
  · intro h t r hr
    obtain ⟨w,hw,u,v⟩ := h t r hr
    dsimp; rw [u,v]
    constructor
    · convert (show 0 < r^2*w by positivity) using 1
      linear_combination r^2*w*(sin_sq_add_cos_sq t)
    · ring
  · intro h t r hr
    specialize h t r hr
    dsimp at h
    generalize F (r*cos t) (r*sin t) = f at *
    generalize H (r*cos t) (r*sin t) = g at *
    refine ⟨(r*cos t*g-r*sin t*f)/r^2,div_pos h.1 (by positivity),?_⟩
    have hh : cos t*f+sin t*g = G t*(cos t*g-sin t*f) := by
      apply mul_left_cancel₀ hr.ne'
      linear_combination h.2
    constructor
    · field_simp
      linear_combination -f*(sin_sq_add_cos_sq t) + cos t*hh
    · field_simp
      linear_combination -g*(sin_sq_add_cos_sq t) + sin t*hh
def entry (Y : ℂ → ℂ) (t : ℝ) :=
  let z := Complex.exp ((t:ℂ)*Complex.I)
  z*deriv Y z

def massAt {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :=
  b i * ∏ j, (b i + arc (a i) (a j) + b j)^2

theorem audit (m : ℕ) (hm : 0 < m) (p M w : ℝ) (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
    ∀ (a b : Fin m → ℝ) (A : ℝ → ℝ) (Y Z : ℂ → ℂ),
    (∀ i, 0 ≤ b i ∧ b i ≤ 1) → (∀ t, p ≤ A t ∧ A t ≤ M) →
    (∀ x y, (1+π)*|A y-A x| ≤ M*arc x y) →
    AnalyticOnNhd ℂ Y (Metric.closedBall 0 (exp w)) →
    (∀ t : ℝ, Z t = (A t : ℂ)) →
    (∀ z : ℂ, |z.im| ≤ w → ‖Z z‖ ≤ M) →
    (∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ Z z) →
    (∀ t, 1 + (entry Y t).re =
      A t * ∏ i, (b i^2+2*(1-b i)*(1-cos (t-a i)))) →
    ∀ ρ, IsLeast (Set.range (massAt a b)) ρ → ρ ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, kin F H (fun t => -(entry Y (2*t)).im-d) →
    ∃ k : ℕ, IsLeast {j | strict F H j} k ∧
      let S := if ρ = 0 then 1/d else log (1+ρ/d)/ρ
      S ≤ B*k ∧ (k:ℝ) ≤ (4*B+4)*S := by
  obtain ⟨τ,B,pt,pb,law⟩ := Soft.collisionLaw m hm pp pm pw
  refine ⟨τ,B,pt,pb,?_⟩
  intro a b A Y Z hb hA lip an reZ cap hol fac ρ least sm d pd dd F H kinF
  let P : Profile m p M :=
    ⟨hm,a,b,fun i => (hb i).1,fun i => (hb i).2,A,fun t => (hA t).1,
      fun t => (hA t).2,fun x y => (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 1+π)).trans (lip x y)⟩
  have matchP : Match P w Y := by
    refine ⟨an,Z,reZ,cap,hol,?_⟩
    intro t
    rw [show 1+(D Y t).re = _ from fac t]
    unfold Profile.U Ordered.raw Profile.s Ordered.base
    apply congrArg (A t * ·)
    apply prod_congr rfl
    intro i _
    change _ = b i^2+2*(1-b i)*(1-cos (arc t (a i)))
    rw [arc,center,cos_abs,Real.cos_add_int_mul_two_pi]
  have mm (i) : P.mu i = massAt a b i := by
    simp [Profile.mu,Profile.off,Collision.mass,P,massAt,add_assoc]
  have id : P.rho = ρ := by
    obtain ⟨i,hi⟩ := least.1
    exact le_antisymm ((P.least i).trans_eq ((mm i).trans hi))
      (least.2 ⟨P.index,(mm P.index).symm⟩)
  have f := law P Y matchP
  rw [id] at f
  obtain ⟨k,hk,low,u,v⟩ := f sm d pd dd F H ((rotation F H _).mpr kinF)
  refine ⟨k,⟨(equivalence F H k).mp hk,fun j hj => low j ((equivalence F H j).mpr hj)⟩,?_⟩
  simpa only [Collision.scale,one_div] using And.intro u v
end AuditSpec
