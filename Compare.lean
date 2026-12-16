module

public import Scales

@[expose] public section

open Finset Real Balanced Collision
noncomputable section
namespace Ordered
variable {m : ℕ}
theorem scale_prod {u v : Fin m → ℝ} {a : ℝ} (au : ∀ i, 0 ≤ u i)
    (le : ∀ i, u i ≤ a*v i) :
    (∏ i, (u i)^2) ≤ (a^2)^m * ∏ i, (v i)^2 := by
  have cmp := prod_le_prod₀ (s:=univ) (f:=fun i => (u i)^2)
    (fun _ _ => sq_nonneg _) (fun i _ => pow_le_pow_left₀ (au i) (le i) 2)
  simpa only [mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using cmp
namespace Frame
variable (f : Frame m)
theorem tbound (i : Fin m) : f.t ≤ f.d i * (4^m*f.S) := by
  obtain ⟨j,_,mn⟩ := exists_min_image univ f.d ⟨i,mem_univ i⟩
  have p := f.hp j
  have a : ∀ k, f.h j+(f.a j k+f.b k) ≤ 2*f.d k := by
    intro k
    have := mn k (mem_univ k)
    unfold d at *
    linarith [f.hr j,f.br k,f.ta j k]
  have u := scale_prod (u:=fun k => f.h j+(f.a j k+f.b k)) (v:=f.d) (a:=2)
    (fun k => by linarith [f.bn k,f.an j k]) a
  norm_num at u
  rw [←f.eq j,mass]
  apply mul_le_mul _ u (by apply prod_nonneg;intros;positivity) (f.dp i).le
  exact le_trans (show f.h j ≤ f.d j by unfold d;linarith [f.hr j,f.sn j]) (mn i (mem_univ i))
theorem hbound (i : Fin m) (hi : f.core i) : f.h i * f.S ≤ 4^m*f.t := by
  have a : ∀ k, f.d k ≤ 2*(f.h i+(f.a i k+f.b k)) := by
    intro k
    unfold d r
    rw [←le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith [hi.2,f.lip i k,f.ts i k,f.bn k,f.hp i,f.an i k]
  have u := scale_prod (u:=f.d) (v:=fun k => f.h i+(f.a i k+f.b k)) (a:=2)
    (fun k => (f.dp k).le) a
  norm_num at u
  rw [←f.eq i,mass,mul_left_comm]
  exact mul_le_mul_of_nonneg_left u (f.hp i).le
theorem outside (he : ∀ i, ¬ f.core i) : f.S ≤ (9*J)^m*f.B := by
  have a : ∀ i, f.d i ^ 2 ≤ 9*J*base (f.b i) (f.s i) := by
    intro i
    have h := he i
    unfold core at h
    have v : f.d i ≤ 3*(f.b i+f.s i) := by
      unfold d r
      rw [←le_sub_iff_add_le,max_le_iff]
      have := f.sn i
      have := f.bn i
      by_cases p : f.b i ≤ f.h i
      · have : ¬ f.s i ≤ f.h i/2 := fun z => h ⟨p,z⟩
        constructor <;> linarith
      · constructor <;> linarith
    nlinarith only [pow_le_pow_left₀ (f.dp i).le v 2,
      (base_bounds (f.bn i) (f.bo i) (f.sn i) (f.sp i)).1]
  have y := prod_le_prod₀ (s:=univ) (f:=fun i => f.d i ^ 2)
    (fun _ _ => sq_nonneg _) (fun i _ => a i)
  simpa only [S,B,mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using y
theorem bnn : 0 ≤ f.B := by
  apply prod_nonneg
  intro i _
  unfold base
  nlinarith [cos_le_one (f.s i),f.bo i]
theorem kabs (i : Fin m) : f.d i * |K (f.r i) (f.y i)| ≤ C :=
  kernel_abs (f.rp i) (f.hr i) (f.yp i) (f.ty i) (f.sn i)
theorem low_d (i j : Fin m) (hi : f.core i) : f.h i ≤ 2*f.d j := by
  unfold d
  linarith [f.lip j i,f.ta j i,hi.2,f.hr j]
end Frame
end Ordered
