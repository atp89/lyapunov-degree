module

public import SeamExistence

@[expose] public section

open Real Collision Metric Finset DegreeLaw
noncomputable section
namespace Soft
variable {m : ℕ} {p M w : ℝ} (P : Profile m p M) (t : ℝ) (σ : Equiv.Perm (Fin m))
def arrange : Profile m p M where
  many := P.many
  a i := shifted (P.a (σ i)) t
  b i := P.b (σ i)
  bn i := P.bn (σ i)
  bo i := P.bo (σ i)
  A := P.A
  ap := P.ap
  cap := P.cap
  lip := P.lip
theorem turnArc (x y : ℝ) : arc (shifted x t) y = arc x y := by
  have v := arc_lip (shifted x t) x y
  rwa [sameSite,abs_nonpos_iff,sub_eq_zero] at v
theorem turnArc' (x y : ℝ) : arc x (shifted y t) = arc x y := by
  rw [arc_symm,turnArc,arc_symm]
theorem arrangeU (s : ℝ) : (arrange P t σ).U s = P.U s := by
  unfold Profile.U Ordered.raw Profile.s
  simp only [arrange,turnArc']
  exact congrArg (P.A s * ·) (Equiv.prod_comp σ (fun j => Ordered.base (P.b j) (arc s (P.a j))))
theorem arrangeMass (i : Fin m) : (arrange P t σ).mu i = P.mu (σ i) := by
  unfold Profile.mu mass Profile.off
  simp only [arrange,turnArc,turnArc']
  exact congrArg (P.b (σ i) * ·) (Equiv.prod_comp σ
    (fun j => (P.b (σ i)+(arc (P.a (σ i)) (P.a j)+P.b j))^2))
theorem arrangeRho : (arrange P t σ).rho = P.rho := by
  have a := (arrange P t σ).least (σ.symm P.index)
  rw [arrangeMass,σ.apply_symm_apply] at a
  exact le_antisymm a ((P.least _).trans_eq (arrangeMass P t σ _).symm)
def arrangeMatch {Y : ℂ → ℂ} (h : Match P w Y) : Match (arrange P t σ) w Y where
  analytic := h.analytic
  Z := h.Z
  realZ := h.realZ
  cap := h.cap
  hol := h.hol
  law s := (h.law s).trans (arrangeU P t σ s).symm
theorem ordered : ∃ t σ, Placement (arrange P t σ) (clearance m) := by
  obtain ⟨x,h⟩ := seam P.a
  let v := fun i => shifted (P.a i) x
  let f := Tuple.sort v
  have bound (i) := shiftedBound (P.a (f i)) x _ (h (f i))
  have span (j i : Fin m) : v (f i)-v (f j) ≤ 2*π-2*clearance m := by
    unfold v;linarith [(bound i).2,(bound j).1]
  refine ⟨x,f,fun j i _ => span j i,?_⟩
  intro j i lt
  exact metricOrder (Tuple.monotone_sort v lt.le)
    ((span j i).trans (by linarith [clearancePos m]))

/-- Two-sided bounds for the minimum total degree among all strict polynomial
certificates of the specified rotating field. Constants precede the choice
of profile, generator, damping and field. No placement or witness argument. -/
theorem collisionLaw (m : ℕ) (hm : 0 < m) {p M w : ℝ} (pp : 0 < p) (pm : 0 < M) (pw : 0 < w) :
    ∃ τ B : ℝ, 0 < τ ∧ 1 ≤ B ∧
    ∀ (P : Profile m p M) (Y : ℂ → ℂ), Match P w Y → P.rho ≤ τ →
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ F H, Rotates F H (angular Y d) →
    degreeBounds F H P.rho d B := by
  obtain ⟨τ,B,pt,pb,law⟩ := placedLaw hm pp pm pw (clearancePos m) (clearanceCap m)
  refine ⟨τ,B,pt,pb,?_⟩
  intro P Y h small d pd dd F H rot
  obtain ⟨t,σ,ord⟩ := ordered P
  have b := law (arrange P t σ) Y (arrangeMatch P t σ h) ord
  rw [arrangeRho] at b
  exact b small d pd dd F H rot
end Soft
