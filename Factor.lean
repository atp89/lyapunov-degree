module
public import Dual
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Cubic
open Complex Module
open scoped ComplexConjugate
noncomputable section

open Filter Topology
variable {a b : ℤ} {p q : F} {n : ℕ}

private def root (x : ℝ) := Z 1 - K (Z 1 x)
private theorem nz (i : ℤ) (x : ℝ) : Z i x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (zinv i x)

private theorem divMono (x : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (i : ℤ) (s : a ≤ i) (t : i ≤ b) :
    ∃ g, Poly a (b-1) g ∧ Z i - K (Z i x) = root x * g := by
  induction i using Int.inductionOn' (b:=0) with
  | zero => exact ⟨0,.zero,by rw [z0,Pi.one_apply,k1,sub_self,mul_zero]⟩
  | succ i h ih =>
    obtain ⟨g,f,e⟩ := ih (by omega) (by omega)
    refine ⟨Z i + K (Z 1 x)*g,.add (.mono _ (by omega) (by omega)) (.scale _ f),?_⟩
    rw [←zmul,Pi.mul_apply,←kmul,mul_add,mul_left_comm (root x) (K _),←e]
    unfold root; ring
  | pred i h ih =>
    obtain ⟨g,f,e⟩ := ih (by omega) (by omega)
    refine ⟨K (Z 1 x)⁻¹*(g-Z (i-1)),.scale _ (f.sub (.mono _ s (by omega))),?_⟩
    rw [mul_left_comm (root x),mul_sub,←e]
    have eq : Z i = Z (i-1)*Z 1 := by rw [zmul,sub_add_cancel]
    rw [eq,Pi.mul_apply,←kmul]
    unfold root
    have e1 : K (Z 1 x)⁻¹ * K (Z 1 x) = 1 := by rw [kmul,inv_mul_cancel₀ (nz _ _),k1]
    linear_combination (K (Z (i-1) x)-Z (i-1))*e1

private theorem divRoot (x : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (h : Poly a b p) :
    ∃ g, Poly a (b-1) g ∧ p - K (p x) = root x * g := by
  induction h with
  | zero => exact ⟨0,.zero,by simp⟩
  | mono i s t => exact divMono x ha hb i s t
  | add _ _ u v =>
    obtain ⟨g,f,e⟩ := u
    obtain ⟨j,k,l⟩ := v
    exact ⟨_,f.add k,by rw [Pi.add_apply,←kadd,add_sub_add_comm,e,l,mul_add]⟩
  | scale c _ u =>
    obtain ⟨g,f,e⟩ := u
    exact ⟨_,f.scale c,by rw [Pi.mul_apply,show K c x = c from rfl,←kmul,
        ←mul_sub,e,mul_left_comm]⟩

private theorem rd (x y : ℝ) : HasDerivAt (root x) (Z 1 y * (2*(1:ℤ)*I)) y :=
  (zd 1 y).sub_const _
private theorem rn (y : ℝ) : Z 1 y * (2*((1:ℤ):ℂ)*I) ≠ 0 := by
  exact mul_ne_zero (nz _ _) (mul_ne_zero (by norm_num) I_ne_zero)
private theorem rz (x : ℝ) : root x x = 0 := sub_self _

private def nn (f : F) := ∀ y, 0 ≤ (f y).re ∧ (f y).im = 0

private theorem removeRoot (x : ℝ) (hc : Continuous q)
    (h : nn (root x * star (root x) * q)) : nn q := by
  have good (y : ℝ) (ne : root x y ≠ 0) : 0 ≤ (q y).re ∧ (q y).im = 0 := by
    have eq := h y
    simp only [Pi.mul_apply,Pi.star_apply,star_def,mul_conj,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at eq
    have pos := normSq_pos.mpr ne
    exact ⟨nonneg_of_mul_nonneg_right eq.1 pos,(mul_eq_zero.mp eq.2).resolve_left pos.ne'⟩
  have closed : IsClosed {y | 0 ≤ (q y).re ∧ (q y).im = 0} :=
    (isClosed_le continuous_const (continuous_re.comp hc)).inter (isClosed_eq (continuous_im.comp hc) continuous_const)
  intro y
  by_contra bad
  have ev : root x =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [closed.isOpen_compl.mem_nhds (x:=y) bad] with t ht
    exact of_not_not fun ne => ht (good t ne)
  exact rn y ((rd x y).unique ((hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq ev))

private theorem factor (h : Band (n+1) p) (h0 : nn p) :
    ∃ (m x : ℝ) (q : F), 0 ≤ m ∧ Band n q ∧ nn q ∧
        p = K m + root x * star (root x) * q := by
  have pc := h.diff.continuous
  have pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 0+2*Real.pi by linarith)) (continuous_re.comp pc).continuousOn
  have mn : IsMinOn (ReF p) Set.univ x := by
    intro y _
    obtain ⟨t,ht,eq⟩ := h.per.exists_mem_Ico pos y 0
    change (p x).re ≤ (p y).re; rw [eq]; exact hx (Set.Ico_subset_Icc_self ht)
  obtain ⟨g,f,eq⟩ := divRoot x (by omega) (by omega) h
  have der := (rd x x).mul (f.diff x).hasDerivAt
  rw [rz,zero_mul,add_zero,←eq] at der
  have dz : Z 1 x * (2*↑(1:ℤ)*I) * g x = 0 := by
    apply Complex.ext
    · have low : IsLocalMin (reCLM ∘ (p - K (p x))) x := by
        filter_upwards with y
        change (p x - p x).re ≤ (p y - p x).re
        rw [sub_re,sub_re]; have m : (p x).re ≤ (p y).re := mn (Set.mem_univ y); linarith
      exact IsLocalMin.hasDerivAt_eq_zero low (reCLM.hasFDerivAt.comp_hasDerivAt x der)
    · have low : IsLocalMin (imCLM ∘ (p - K (p x))) x := by
        filter_upwards with y
        change (p x - p x).im ≤ (p y - p x).im
        rw [sub_im,sub_im,(h0 x).2,(h0 y).2]
      exact IsLocalMin.hasDerivAt_eq_zero low (imCLM.hasFDerivAt.comp_hasDerivAt x der)
  have gx := (mul_eq_zero.mp dz).resolve_left (rn x)
  obtain ⟨r,u,v⟩ := divRoot x (by omega) (by omega) f.conjP
  rw [Pi.star_apply,gx,star_zero,k0,sub_zero] at v
  have e : p - K (p x) = root x * star (root x) * star r := by
    rw [eq,←star_star g,v,star_mul]; ring
  have b : Band n (star r) := u.conjP.up (by omega) (by omega)
  refine ⟨(p x).re,x,star r,(h0 x).1,b,removeRoot x b.diff.continuous ?_,?_⟩
  · rw [←e]
    intro t; simp only [Pi.sub_apply,K,sub_re,sub_im,(h0 t).2,(h0 x).2,sub_self,
      and_true,sub_nonneg]; exact mn (Set.mem_univ t)
  · rw [←e,show ((p x).re:ℂ) = p x by apply Complex.ext <;> simp [(h0 x).2]]; ring


variable {M : Mean} {N j : ℕ}
private def good (M : Mean) (p : F) := p = 0 ∨ 0 < (M p).re
private theorem plus (f : good M p) (g : good M q) : good M (p+q) := by
  rcases f with rfl | a
  · simpa using g
  rcases g with rfl | b
  · rw [add_zero]; exact .inr a
  right; rw [map_add,add_re]; exact add_pos a b
private theorem constGood (pd : PD N M) (h : AP j p) (l : j ≤ N) (m : ℝ) (hm : 0 ≤ m) :
    good M (K m*(p*star p)) := by
  rcases hm.eq_or_lt with rfl | pos
  · left; simp
  by_cases e : p = 0
  · left; simp [e]
  right
  rw [mk,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_pos pos (pd p (h.up le_rfl (by omega)) e)

private theorem testGood (pd : PD N M) (h : Band n p) (r : nn p) (g : AP j q)
    (le : n+j ≤ N) : good M (p*(q*star q)) := by
  induction n generalizing p j q with
  | zero =>
    obtain ⟨c,f⟩ := h.splitTop
    have e := sub_eq_zero.mp (f.empty (by simp))
    rw [Nat.cast_zero,z0,mul_one] at e
    subst p
    have he : c = (c.re:ℂ) := by
      apply Complex.ext
      · rfl
      · exact (r 0).2
    rw [he]; exact constGood pd g (by omega) _ (r 0).1
  | succ n ih =>
    obtain ⟨m,x,t,hm,ht,hr,eq⟩ := factor h r
    have b : AP 1 (root x) :=
      .sub (.mono _ (by omega) (by omega)) (.cn _ le_rfl (by omega))
    have f : AP (j+1) (q*root x) := (g.mul b).up (by omega) (by omega)
    rw [eq,add_mul]
    apply plus (constGood pd g (by omega) m hm)
    rw [show root x * star (root x) * t * (q * star q) =
      t * ((q * root x) * star (q*root x)) by rw [star_mul]; ring]
    exact ih ht hr f (by omega)

public theorem dualIff {C z : ℝ} (hn : 0 < n) :
    ¬ HasResidual (2*n) C z ↔
      ∃ M : Mean, RealM M ∧ M 1 = 1 ∧ Moments n C z M ∧ PD (n+1) M := by
  refine ⟨dualExists hn,?_⟩
  rintro ⟨M,_,_,mom,pd⟩ ⟨u,v,f,h,x,pos⟩
  have b := (bandL (C:=C) (z:=z) (bandTrace f)).neg
  rw [formL f,neg_neg] at b
  have a := testGood pd b (fun t => ⟨h t,rfl⟩) (show AP 0 1 from .one le_rfl (by omega)) (by omega)
  rw [star_one,mul_one,mul_one] at a
  rcases a with eq | high
  · have e := congrFun eq x
    simp only [fromR,Pi.zero_apply,ofReal_eq_zero] at e
    exact pos.ne' e
  · rw [(formsKill hn).mp mom u v f,zero_re] at high; exact lt_irrefl _ high

end
end Cubic
