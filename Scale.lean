module
public import Ramp
public import Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Cubic
noncomputable section

/-- Linear coefficient law. For the cubic application use C = 2/b. -/
@[expose] public def linearRate (C : ℝ) (N i : ℕ) := C*((i:ℝ)+1)/(N:ℝ)

/-- The chosen integer length balances the two contributions to the scale. -/
@[expose] public def Balanced (N L : ℕ) (m : ℝ) :=
  2 ≤ L ∧ (L:ℝ)^3+m*(L:ℝ)^5 ≤ N ∧ (N:ℝ) ≤ 32*((L:ℝ)^3+m*(L:ℝ)^5)

private theorem facts (N L : ℕ) (m : ℝ) (hm : 0 ≤ m) (b : Balanced N L m) :
    0 < L ∧ L ≤ N ∧ (0:ℝ) < N ∧ 4*(L:ℝ) ≤ N ∧ (L:ℝ)^3 ≤ N ∧ m*(L:ℝ)^5 ≤ N := by
  obtain ⟨len,lo,_⟩ := b
  have two : (2:ℝ) ≤ L := by exact_mod_cast len
  have l3 := (le_add_of_nonneg_right (by positivity : 0 ≤ m*(L:ℝ)^5)).trans lo
  have l4 : 4*(L:ℝ) ≤ N := by
    have q : (4:ℝ) ≤ (L:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ L by positivity),l3]
  have lt : (L:ℝ) ≤ N := by linarith
  exact ⟨by omega,by exact_mod_cast lt,by linarith,l4,l3,
    (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ (L:ℝ)^3)).trans lo⟩

private theorem rate_pos (N : ℕ) (C : ℝ) (hC : 0 < C) (hN : (0:ℝ) < N) :
    ∀ i < N, 0 < linearRate C N i := by
  intro i _
  unfold linearRate
  positivity

private theorem sqdrop (N i : ℕ) (C : ℝ) (hN : (0:ℝ) < N) (hi : i < N) :
    ((N:ℝ)-(i+1:ℝ))*C^2 ≤ (N:ℝ)*(C^2-(linearRate C N i)^2) ∧
    (N:ℝ)*(C^2-(linearRate C N i)^2) ≤ 2*((N:ℝ)-(i+1:ℝ))*C^2 := by
  have bound : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have nn := sub_nonneg.mpr bound
  unfold linearRate
  constructor
  · field_simp
    linarith only [show 0 ≤ ((N:ℝ)-(i+1:ℝ))*C^2*(i+1:ℝ) by positivity]
  · field_simp
    linarith only [show 0 ≤ ((N:ℝ)-(i+1:ℝ))^2*C^2 by positivity]

/-- Upper bound on the squared rotation parameter of every admissible orbit. -/
public theorem cubic_upper (N L : ℕ) (m a C z : ℝ) (b : Balanced N L m)
    (hm : 0 ≤ m) (ha : 0 < a) (margin : 2*a ≤ 1-m)
    (hC : 0 < C) (rel : C^2 = 4*(1-m)^3) (hz : 0 < z)
    (o : Orbit N (linearRate C N) z) :
    z^2-m^3 ≤ (m+1500/(a*(L:ℝ)^2))*(1000000/(a*(L:ℝ)^4)) := by
  obtain ⟨len,le,hN,l4,l3,m5⟩ := facts N L m hm b
  let H := 2*(L:ℝ)/N
  have half : H ≤ 1/2 := by unfold H; rw [div_le_iff₀ hN]; linarith
  have m1 : m < 1 := by linarith
  have k : a ≤ (1-H)*(1-m) := by nlinarith
  apply window_bound N (N-L) L _ _ _ a H len (by omega) (rate_pos _ _ hC hN)
    hz hm m1 ha (by unfold H; positivity) (by linarith) k _ _ _ o
  · unfold H; field_simp; linarith only [l3,hN]
  · unfold H; field_simp; linarith only [m5,hN]
  · intro i hi
    have d := (sqdrop N (N-L+i) C hN (by omega)).2
    have aux : (N:ℝ)-(((N-L+i:ℕ):ℝ)+1) ≤ L := by
      rw [Nat.cast_add,Nat.cast_sub le]; linarith [show (0:ℝ) ≤ i by positivity]
    apply le_of_mul_le_mul_left _ hN
    rw [show 4*(1-H)*(1-m)^3 = (1-H)*C^2 by rw [rel]; ring]
    have h : (N:ℝ)*H = 2*L := by unfold H; field_simp
    linarith only [d,mul_le_mul_of_nonneg_right aux (sq_nonneg C),congrArg (fun x : ℝ => x*C^2) h]


private theorem bulkDrop (N L i : ℕ) (C a m e D : ℝ)
    (hi : i < N) (early : i+1 ≤ N+1-L) (hm : 0 ≤ m)
    (ha : 0 < a) (he : 0 < e) (hd : 0 < D) (cq : 4*a ≤ C^2)
    (b : Balanced N L m) (small : e*(L:ℝ)^2 ≤ 1) (law : 256*D*(L:ℝ)^2 = a*e) :
    (linearRate C N i)^2*(m+e) + 4*D ≤ 4*(1-m)^3*(m+e) + (C^2-4*(1-m)^3)*(m+e) := by
  obtain ⟨len,le,hN,_,_,_⟩ := facts N L m hm b
  have two := b.1
  have up : (N:ℝ) ≤ 32*((L:ℝ)^3 + m*(L:ℝ)^5) := b.2.2
  have away : (L:ℝ) ≤ 2*((N:ℝ)-((i:ℝ)+1)) := by
    have q : (L:ℝ)+2*((i:ℝ)+1) ≤ 2*(N:ℝ) := by exact_mod_cast (show L+2*(i+1) ≤ 2*N by omega)
    linarith
  have base : 4*D*(N:ℝ) ≤ (L:ℝ)*a*(m+e)/2 := by
    have q := mul_le_mul_of_nonneg_right up hd.le
    have eq := congrArg (fun x : ℝ => x*((L:ℝ)+m*(L:ℝ)^3)) law
    have g := mul_le_mul_of_nonneg_left small (show 0 ≤ (L:ℝ)*a*m by positivity)
    linarith only [q,eq,g]
  have drop : 2*(L:ℝ)*a ≤ (N:ℝ)*(C^2-(linearRate C N i)^2) := by
    apply le_trans _ (sqdrop N i C hN hi).1
    have q := mul_le_mul_of_nonneg_right away ha.le
    have j := mul_le_mul_of_nonneg_left cq (show 0 ≤ (N:ℝ)-((i:ℝ)+1) by linarith)
    linarith only [q,j]
  apply le_of_mul_le_mul_left _ hN
  linarith only [base,mul_le_mul_of_nonneg_right drop (show 0 ≤ m+e by positivity),
    show 0 ≤ (L:ℝ)*a*(m+e) by positivity]

@[expose] public def offset (a : ℝ) (L : ℕ) := a^3/(16384*(L:ℝ)^2)
@[expose] public def liftSize (a : ℝ) (L : ℕ) := a*offset a L/(256*(L:ℝ)^2)

/-- A positive parameter in the indicated band always admits an orbit.
The coefficient law is linear, including at the transition m = 0. -/
public theorem cubic_lower (N L : ℕ) (m a C z : ℝ) (b : Balanced N L m)
    (hm : 0 ≤ m) (ha : 0 < a) (margin : 2*a ≤ 1-m)
    (floorQ : a ≤ (1-m)^3)
    (hC : 0 < C) (rel : C^2 = 4*(1-m)^3) (hz : 0 < z)
    (gap : z^2 ≤ m^3+(m+offset a L)*liftSize a L/4) :
    Orbit N (linearRate C N) z := by
  obtain ⟨len,le,hN,_,_,_⟩ := facts N L m hm b
  have lp : 0 < (L:ℝ) := by exact_mod_cast len
  have lo : 1 ≤ (L:ℝ) := by exact_mod_cast len
  have hu : a ≤ 1 := by linarith
  let e := offset a L
  let D := liftSize a L
  have he : 0 < e := by unfold e offset; positivity
  have hd : 0 < D := by unfold D liftSize offset; positivity
  have law : 256*D*(L:ℝ)^2 = a*e := by unfold D liftSize e; field_simp
  have spec : 16384*e*(L:ℝ)^2 = a^3 := by unfold e offset; field_simp
  have ub : a^3 ≤ a := by
    linarith only [mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith) ha.le]
  have small : e*(L:ℝ)^2 ≤ 1 := by linarith
  apply ramp_bound N (N+1-L) _ _ _ a e D (by omega) hz (rate_pos _ _ hC hN)
    hm (by linarith) ha hu he hd floorQ _ _ _ _ _ gap
  · have h : e ≤ e*(L:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (L:ℝ)^2 by nlinarith) he.le]
    linarith
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos lp)
    linarith only [congrArg (fun x : ℝ => x*e) spec,congrArg (fun x : ℝ => x*a^2) law,
      show 0 < a^3*e by positivity]
  · rw [show N+1-(N+1-L) = L by omega]
    linarith only [law,show 0 < a*e by positivity]
  · intro i hi early
    have g := bulkDrop N L i C a m e D hi early hm ha he hd (by linarith) b small law
    rw [rel,sub_self,zero_mul,add_zero] at g
    exact g
  · intro i hi
    rw [←rel]
    have d := (sqdrop N i C hN hi).1
    have q : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    have p : 0 ≤ ((N:ℝ)-(i+1:ℝ))*C^2 := mul_nonneg (sub_nonneg.mpr q) (sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (p.trans d) hN)


private theorem balanceStep (m : ℝ) (hm : 0 ≤ m) (l : ℝ) (hl : 1 ≤ l) :
    (l+1)^3+m*(l+1)^5 ≤ 32*(l^3+m*l^5) := by
  have cmp : l+1 ≤ 2*l := by linarith
  have nn : 0 ≤ l+1 := by linarith
  have p := pow_le_pow_left₀ nn cmp 3
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cmp 5) hm
  linarith only [p,q,show 0 ≤ l^3 from pow_nonneg (by linarith) _]

/-- Every length at least forty has a suitable integer window, uniformly in m. -/
public theorem balance_exists (N : ℕ) (m : ℝ) (big : 40 ≤ N) (hm : 0 ≤ m)
    (hu : m ≤ 1) : ∃ L, Balanced N L m := by
  classical
  let f (i : ℕ) : ℝ := (i:ℝ)^3 + m*(i:ℝ)^5
  have ex : ∃ i : ℕ, (N:ℝ) < f i := by
    refine ⟨N+1,?_⟩
    unfold f
    push_cast
    linarith only [show 0 ≤ m*((N:ℝ)+1)^5 by positivity,show (0:ℝ) ≤ N by positivity,
      show 0 ≤ (N:ℝ)^2 by positivity,show 0 ≤ (N:ℝ)^3 by positivity]
  let J := Nat.find ex
  have high : (N:ℝ) < f J := Nat.find_spec ex
  have gt : 2 < J := by
    by_contra! h
    have low : (J:ℝ) ≤ 2 := by exact_mod_cast h
    have b : (40:ℝ) ≤ N := by exact_mod_cast big
    have h5 := mul_le_mul hu (pow_le_pow_left₀ (by positivity) low 5) (by positivity) (by norm_num)
    unfold f at high
    linarith only [high,b,h5,pow_le_pow_left₀ (by positivity) low 3]
  let L := J-1
  have len : 2 ≤ L := by unfold L; omega
  have small : ¬ (N:ℝ) < f L := Nat.find_min ex (show L < J by unfold L; omega)
  refine ⟨L,len,le_of_not_gt small,?_⟩
  have one : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  unfold f at high
  rw [show J = L+1 by unfold L; omega,Nat.cast_add,Nat.cast_one] at high
  exact high.le.trans (balanceStep m hm L one)

end
end Cubic

