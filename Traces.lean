module

public import Law
public import Degree

@[expose] public section

open Real Finset Cubic
noncomputable section
namespace Collision
theorem binary_sum {D : ℕ} {u : ℝ → ℝ → ℝ} (f : Binary D u) :
    ∃ c : ℕ → ℝ, ∀ x y, u x y = ∑ i ∈ range (D+1), c i*x^i*y^(D-i) := by
  induction f with
  | zero k => exact ⟨fun _ => 0, by simp⟩
  | term c i j =>
    refine ⟨fun k => if k=i then c else 0,?_⟩
    intro x y
    simp [ite_mul,mem_range,show i < i+j+1 by omega]
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨fun j => a j + b j,by intro x y; simp only [ha,hb,add_mul,sum_add_distrib]⟩

theorem form_slice {D : ℕ} {u v : ℝ → ℝ → ℝ} (f : Form D u v) :
    Slice D (fun t => u (cos t) (sin t)) := by
  obtain ⟨c,h⟩ := binary_sum (plain f)
  exact ⟨⟨c,fun t => h _ _⟩,fun t => (Cubic.angular f t).differentiableAt⟩

theorem slice_form {D : ℕ} {p : ℝ → ℝ} (hp : Slice D p) :
    ∃ u v, Form D u v ∧ p = (fun t => u (cos t) (sin t)) := by
  obtain ⟨c,h⟩ := hp.1
  have aux (k : ℕ) (hk : k ≤ D+1) :
      Binary D (fun x y => ∑ i ∈ range k, c i*x^i*y^(D-i)) := by
    induction k with
    | zero => simp only [range_zero,sum_empty]; exact .zero _
    | succ k ih =>
      simp only [sum_range_succ]
      apply Binary.add (ih (by omega))
      have a := Binary.term (c k) k (D-k)
      rw [Nat.add_sub_of_le (by omega : k ≤ D)] at a
      exact a
  obtain ⟨v,f⟩ := liftBinary (aux (D+1) le_rfl)
  exact ⟨_,v,f,funext h⟩

def critical (d t : ℝ) := cos (2*t) - d
theorem critical_weak {D : ℕ} {d : ℝ} (h : Hom (critical d) D false) :
    Weak D 2 d := by
  obtain ⟨p,hp,pos,sl⟩ := h
  obtain ⟨u,v,f,rfl⟩ := slice_form hp
  refine ⟨u,v,f,⟨_,_,cos_sq_add_sin_sq 0,pos 0⟩,?_⟩
  intro x y hxy
  obtain ⟨t,rfl,rfl⟩ := unitParam hxy
  refine ⟨(pos t).le,?_⟩
  simpa [drift,critical,cos_two_mul',J,(Cubic.angular f t).deriv] using sl t

theorem critical_strict {D : ℕ} {d : ℝ} (hd : 0 < d) (hp : 0 < D)
    (g : PositiveWeak D 2 (d/2)) : Hom (critical d) D true := by
  obtain ⟨u,v,f,h⟩ := g
  refine ⟨_,form_slice f,fun t => (h _ _ (cos_sq_add_sin_sq t)).1,?_⟩
  intro t
  obtain ⟨a,b⟩ := h _ _ (cos_sq_add_sin_sq t)
  simp [drift,critical,cos_two_mul',(Cubic.angular f t).deriv]
  unfold J at b
  linarith only [b,mul_pos (mul_pos (by positivity : 0 < (D:ℝ)) hd) a]
end Collision
