module

public import Conditional

@[expose] public section

open MeasureTheory Collision DegreeLaw DegreeLaw.Tail OneWindow Real
open scoped ComplexConjugate
noncomputable section
namespace Pulse
def kernel (z u : ℂ) := z*u/(1-z*u)
def pt (t : ℝ) := conj (diskArg t)
theorem uone (t) : ‖pt t‖ = 1 := by simp [pt,arg_unit]
variable {μ : Measure ℝ} {a : ℕ → ℂ}
structure Source (μ : Measure ℝ) (a : ℕ → ℂ) where
  z : ℝ → ℂ
  v : ℝ → ℂ
  inside : ∀ t, ‖z t‖ < 1
  terms : ∀ k : ℕ, Integrable (fun t => v t*z t^(k+1)) μ
  moment : ∀ k : ℕ, a k = ∫ t, v t*z t^(k+1) ∂μ
  finite : Summable (fun k : ℕ => ∫ t, ‖v t*z t^(k+1)‖ ∂μ)
namespace Source
variable (A : Source μ a)
def E (s : ℝ) := ‖A.v s‖*(‖A.z s‖/(1-‖A.z s‖))
def integrand (t s : ℝ) := A.v s * kernel (A.z s) (pt t)
theorem ek (t s : ℝ) : HasSum (fun k : ℕ => A.v s*A.z s^(k+1)*neg t k) (A.integrand t s) := by
  have sm := (hasSum_geometric_of_norm_lt_one (show ‖A.z s*pt t‖ < 1 by rw [norm_mul,uone,mul_one];exact A.inside _)).mul_right (A.z s*pt t) |>.mul_left (A.v s)
  unfold integrand kernel
  convert sm using 1
  · funext i; rw [←pow_succ,mul_pow]; unfold neg pt;ring
  · ring
theorem iWave (t : ℝ) :
    wave a t = ∫ s, A.integrand t s ∂μ := by
  let f := fun (k : ℕ) (s : ℝ) => A.v s*A.z s^(k+1)*neg t k
  have fi (k) : Integrable (f k) μ := (A.terms k).mul_const _
  have fsum : Summable (fun k => ∫ s, ‖f k s‖ ∂μ) := by
    simp only [f,norm_mul,unit,mul_one]
    simpa only [norm_mul] using A.finite
  have eq : (fun s => ∑' k, f k s) = A.integrand t := funext fun s => (A.ek t s).tsum_eq
  have h := (hasSum_integral_of_summable_integral_norm fi fsum).tsum_eq
  rw [eq] at h
  rw [←h,wave]
  apply tsum_congr; intro i
  rw [A.moment]; exact (integral_mul_const _ _).symm
def shift (j : ℕ) : Source μ (tail a j) where
  z := A.z
  v := fun s => A.v s * A.z s^(j+1)
  inside := A.inside
  terms k := by
    convert A.terms (k+j+1) using 1
    funext s; rw [mul_assoc,←pow_add,show j+1+(k+1)=k+j+1+1 by omega]
  moment k := by
    rw [tail,A.moment]; congr 1; funext s
    rw [mul_assoc,←pow_add,show j+1+(k+1)=k+j+1+1 by omega]
  finite := by
    have h := A.finite.comp_injective (show Function.Injective (fun i : ℕ => i+j+1) by intro x y he; dsimp at he;omega)
    convert h using 1
    funext k; simp only [Function.comp_apply,mul_assoc,←pow_add,show j+1+(k+1)=k+j+1+1 by omega]
theorem shift_le (j : ℕ) (s : ℝ) : (A.shift j).E s ≤ A.E s := by
  simp only [E,shift,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (A.inside s).le)) (div_nonneg (norm_nonneg _) (sub_nonneg.mpr (A.inside s).le))
end Source
end Pulse

namespace Pulse.Source
open Filter Topology
variable {μ : Measure ℝ} {a : ℕ → ℂ} (A : Source μ a)
theorem secant {z u w : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖=1) (hw : ‖w‖=1)
    {l : ℝ} (pl : 0 ≤ l) (small : l ≤ ‖1-z*u‖) :
    l*‖kernel z w-kernel z u‖ ≤ ‖w-u‖*(‖z‖/(1-‖z‖)) := by
  have rad (t : ℂ) (h : ‖t‖=1) : 1-‖z‖ ≤ ‖1-z*t‖ := by
    simpa [norm_mul,h] using norm_sub_norm_le (1:ℂ) (z*t)
  have pd := sub_pos.mpr hz
  have p := pd.trans_le (rad u hu)
  have q := pd.trans_le (rad w hw)
  have h : kernel z w-kernel z u = z*(w-u)/((1-z*w)*(1-z*u)) := by
    unfold kernel
    have := norm_pos_iff.mp p
    have := norm_pos_iff.mp q
    field_simp;ring
  rw [h,norm_div,norm_mul,norm_mul,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (mul_pos q p) pd]
  calc
    _ = ‖w-u‖*‖z‖*((1-‖z‖)*l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (rad w hw) small pl q.le) (by positivity)

theorem transport {M : ℝ → ℝ} (mi : Integrable M μ) (dom : ∀ s, A.E s ≤ M s)
    (t u : ℝ) {l : ℝ} (pl : 0 ≤ l) (gap : ∀ s, l ≤ ‖1-A.z s*pt t‖) :
    l*‖wave a u-wave a t‖ ≤ ‖pt u-pt t‖ * ∫ s, M s ∂μ := by
  let f := fun (k : ℕ) (s : ℝ) => A.v s*A.z s^(k+1)*(neg u k-neg t k)
  have fi (k) : Integrable (f k) μ := (A.terms k).mul_const _
  have fsum : Summable (fun k => ∫ s, ‖f k s‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => norm_nonneg _) _ (A.finite.mul_right 2)
    intro k
    rw [←integral_mul_const]
    apply integral_mono (fi k).norm ((A.terms k).norm.mul_const _)
    intro s
    dsimp only [f];rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [unit,unit];norm_num)) (norm_nonneg _)
  have sm (v : ℝ) : HasSum (fun k => a k*neg v k) (wave a v) :=
    (series (A.finite.of_norm_bounded (fun k => by rw [A.moment,norm_norm];exact norm_integral_le_integral_norm _)) v).hasSum
  have h : wave a u-wave a t = ∫ s, A.integrand u s-A.integrand t s ∂μ := by
    have e := (hasSum_integral_of_summable_integral_norm fi fsum)
    have eq : (fun s => ∑' k, f k s) = fun s => A.integrand u s-A.integrand t s := by
      funext s;simpa only [f,mul_sub] using ((A.ek u s).sub (A.ek t s)).tsum_eq
    rw [eq] at e
    apply ((sm u).sub (sm t)).unique
    convert e using 1
    funext k;unfold f;rw [integral_mul_const,←A.moment,mul_sub]
  rw [h]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) pl).trans
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => mul_nonneg pl (norm_nonneg _)) (mi.const_mul _)
  apply Filter.Eventually.of_forall; intro s
  dsimp only [integrand]
  rw [←mul_sub,norm_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (secant (A.inside s) (uone t) (uone u) pl (gap s)) (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dom s) (norm_nonneg _)
end Pulse.Source
