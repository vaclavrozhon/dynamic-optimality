module
public import Mathlib

/-! Finite dyadic summation for pooled all-age row descents. All constants
are natural numbers and independent of both the largest height and the
underlying forest. -/
@[expose] public section
namespace SplayAllAge

/-- This loose explicit constant avoids any infinite series. -/
def polyConst (d : ℕ) := (2*(d+1))^d

theorem polynomial_half_power (d g : ℕ) : (g+1)^d ≤ polyConst d * 2^(g/2) := by
  let m := 2*(d+1)
  let q := g/m
  have mp : 0 < m := by dsimp [m]; omega
  have small := Nat.mod_lt g mp
  have eq := Nat.mod_add_div g m
  have bound : g+1 ≤ m*(q+1) := by
    dsimp only [q]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have exp : q+1≤2^q := Nat.lt_two_pow_self
  have qmul : q*d≤g/2 := by
    have mul : m*q ≤ g := Nat.mul_div_le g m
    dsimp only [m] at mul
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith [show q*d*2 ≤ 2*(d+1)*q by nlinarith]
  calc
    (g+1)^d ≤ (m*2^q)^d := Nat.pow_le_pow_left (bound.trans (Nat.mul_le_mul_left m exp)) _
    _ = m^d*2^(q*d) := by rw [Nat.mul_pow,Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) qmul)

/-- The integer triangle majorizes the polynomial-weighted count for one
key after removing its degree-dependent constant. -/
def triangle (t : ℕ) :=
  ∑ g ∈ Finset.range (t+1), 2^(g/2) * (∑ j ∈ Finset.range (t-g+1), 2^j)

private theorem geom (t : ℕ) : (∑ j ∈ Finset.range t, (2:ℕ)^j) ≤ 2^t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ,Nat.pow_succ]; omega

theorem dyadic_triangle : ∀ t, triangle t ≤ 6*2^t
  | 0 => by decide
  | 1 => by decide
  | t+2 => by
    have split : triangle (t+2) =
        2*triangle t + (∑ j ∈ Finset.range (t+2), 2^j) + (∑ j ∈ Finset.range (t+3), 2^j) := by
      unfold triangle
      rw [Finset.sum_range_succ',Finset.sum_range_succ']
      simp only [Nat.zero_add,show 1/2=0 by decide,Nat.sub_zero,pow_zero,one_mul,
        show t+2-1+1=t+2 by omega]
      congr 2
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        have a : (g+1+1)/2 = g/2+1 := by omega
        have b : t+2-(g+1+1) = t-g := by omega
        rw [a,b,Nat.pow_succ]
        ring
    have small := dyadic_triangle t
    have a := geom (t+2)
    have b := geom (t+3)
    rw [split]
    rw [show 2^(t+3) = (2:ℕ)^t*8 by rw [Nat.pow_add]] at b
    rw [show 2^(t+2) = (2:ℕ)^t*4 by rw [Nat.pow_add]] at a ⊢
    omega

private theorem clipSum (S D : Finset ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ S, if a∈D then f a else 0) ≤ ∑ a ∈ D, f a := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2)

theorem single_height (d t : ℕ) (J G : Finset ℕ) :
    (∑ g ∈ G, ∑ j ∈ J, if j+g ≤ t then (g+1)^d*2^j else 0) ≤
      (6*polyConst d)*2^t := by
  classical
  have bound (g : ℕ) :
      (∑ j ∈ J, if j+g≤t then (g+1)^d*2^j else 0) ≤
        if g ∈ Finset.range (t+1) then
          polyConst d* (2^(g/2) * ∑ j ∈ Finset.range (t-g+1),2^j) else 0 := by
    by_cases inside : g≤t
    · have trueG : g ∈ Finset.range (t+1) := Finset.mem_range.mpr (by omega)
      simp only [trueG,↓reduceIte]
      calc
        _ = ∑ j ∈ J, if j ∈ Finset.range (t-g+1) then (g+1)^d*2^j else 0 := by
          apply Finset.sum_congr rfl; intro j _
          have equiv : j+g≤t ↔ j∈Finset.range (t-g+1) := by simp only [Finset.mem_range]; omega
          simp [equiv]
        _ ≤ _ := clipSum _ _ _
        _ = (g+1)^d * ∑ j ∈ Finset.range (t-g+1), 2^j := (Finset.mul_sum ..).symm
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (polynomial_half_power d g)
    · have none : ∀ j, ¬ j+g≤t := by omega
      have noG : g ∉ Finset.range (t+1) := by simp; omega
      simp [none,noG]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun g _ => bound g)
    _ ≤ _ := clipSum _ _ _
    _ = polyConst d * triangle t := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have lift := Nat.mul_le_mul_left (polyConst d) (dyadic_triangle t)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using lift

/-- No per-level population factor occurs, even for arbitrary finite masks
in both axes. Height zero and the level-zero endpoint are permitted. -/
theorem height_packing {V : Type*} (A : Finset V) (h : V → ℕ)
    (d : ℕ) (J G : Finset ℕ) :
    (∑ j ∈ J,∑ g ∈ G,((g+1)^d*2^j)*(A.filter (fun v => j+g≤h v)).card) ≤
      (6*polyConst d)*(∑ v ∈ A,2^(h v)) := by
  classical
  calc
    _ = ∑ j ∈ J,∑ g ∈ G,∑ v ∈ A, if j+g≤h v then (g+1)^d*2^j else 0 := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.sum_filter]; simp [Nat.mul_comm]
    _ = ∑ v ∈ A,∑ g ∈ G,∑ j ∈ J, if j+g≤h v then (g+1)^d*2^j else 0 := by
      rw [Finset.sum_comm]
      apply Eq.trans (Finset.sum_congr rfl (fun g _ => Finset.sum_comm))
      exact Finset.sum_comm
    _ ≤ ∑ v ∈ A,(6*polyConst d)*2^(h v) :=
      Finset.sum_le_sum (fun v _ => single_height d (h v) J G)
    _ = _ := (Finset.mul_sum ..).symm

end SplayAllAge
