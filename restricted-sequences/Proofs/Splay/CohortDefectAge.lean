import Splay.CohortDefectMatching
import Mathlib.Tactic

/-! A productive round retires at least one cohort member. At most d singleton
roots on the full row imply that every contiguous cohort satisfies
2 s' ≤ s+(d+1). Only productive rounds are counted in the age. -/
namespace SplayDefect

def weight (B s : Nat) : Nat :=
  if s=0 then 0 else if s≤B then 2^s else 2^(B+1)*(s-B)

theorem weight_lower (B s : Nat) : s≤weight B s := by
  by_cases z : s=0
  · simp [weight,z]
  by_cases small : s≤B
  · simp [weight,z,small,(Nat.lt_two_pow_self (n := s)).le]
  simp only [weight,ite_eq_right z,ite_eq_right small]
  have L : B+1 ≤ 2^(B+1) := Nat.lt_two_pow_self.le
  have lower:=Nat.mul_le_mul_right (s-B) L
  have sub : 1≤s-B := by omega
  have extra:=Nat.mul_le_mul_left B sub
  nlinarith only [lower,extra,Nat.sub_add_cancel (show B≤s by omega)]

theorem weight_upper (B s : Nat) : weight B s≤2^(B+1)*s := by
  by_cases z : s=0
  · simp [weight,z]
  by_cases small : s≤B
  · simp only [weight,ite_eq_right z,ite_eq_left small]
    apply (Nat.pow_le_pow_right (by decide : 0<2) (show s≤B+1 by omega)).trans
    simpa using Nat.mul_le_mul_left (2^(B+1)) (show 1≤s by omega)
  simp only [weight,ite_eq_right z,ite_eq_right small]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem weight_halves {B s t : Nat} (less : t<s) (balance : 2*t≤s+B) :
    2*weight B t≤weight B s := by
  by_cases zero : t=0
  · simp [weight,zero]
  have nonzero : s≠0 := by omega
  by_cases small : s≤B
  · have smallt : t≤B := by omega
    simp only [weight,ite_eq_right zero,ite_eq_right nonzero,ite_eq_left small,ite_eq_left smallt]
    simpa [pow_succ,Nat.mul_comm] using
      Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤s by omega)
  by_cases smallt : t≤B
  · simp only [weight,ite_eq_right zero,ite_eq_right nonzero,ite_eq_right small,ite_eq_left smallt]
    have cmp : 2*2^t≤2^(B+1) := by
      simpa [pow_succ,Nat.mul_comm] using
        Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤B+1 by omega)
    exact cmp.trans (by simpa using Nat.mul_le_mul_left (2^(B+1)) (show 1≤s-B by omega))
  simp only [weight,ite_eq_right zero,ite_eq_right nonzero,ite_eq_right small,ite_eq_right smallt]
  have cmp:=Nat.mul_le_mul_left (2^(B+1)) (show 2*(t-B)≤s-B by omega)
  simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using cmp

private theorem dyadic_moment (n a : Nat) (w : Nat→Nat)
    (halves : ∀ i, i+1<n→2*w (i+1)≤w i) :
    ∑i∈Finset.range n, ((a+i+1)*w i) ≤ (2*a+4)*w 0 := by
  induction n generalizing a w with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp; nlinarith only [Nat.zero_le (a*w 0),Nat.zero_le (w 0)]
    | succ n =>
      have tail := ih (a+1) (fun i=>w (i+1)) (fun i hi=>halves (i+1) (by omega))
      have next := halves 0 (by omega)
      have sub:=Nat.mul_le_mul_left (a+3) next
      rw [Finset.sum_range_succ']
      have terms (i : Nat) : a+(i+1)+1=(a+1)+i+1 := by omega
      simp only [terms,Nat.zero_add,Nat.add_zero] at *
      nlinarith only [tail,sub]

/-- The actual count of all current member positions, multiplied by their
productive age, costs a fixed multiple of the initial member count. -/
theorem productive_age (B n : Nat) (s : Nat→Nat)
    (smaller : ∀i, i+1<n→s (i+1)<s i)
    (balance : ∀i, i+1<n→2*s (i+1)≤s i+B) :
    ∑i∈Finset.range n, ((i+1)*s i) ≤ 4*2^(B+1)*s 0 := by
  have moment := dyadic_moment n 0 (fun i=>weight B (s i)) (fun i hi=>
    weight_halves (smaller i hi) (balance i hi))
  simp only [Nat.zero_add,Nat.mul_zero] at moment
  have low:=Finset.sum_le_sum (s:=Finset.range n) (fun i _=>Nat.mul_le_mul_left (i+1) (weight_lower B (s i)))
  apply low.trans (moment.trans _)
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (weight_upper B (s 0))

/-- A cutoff of a+B+1 productive rounds leaves at most a 2⁻ᵃ fraction. -/
theorem productive_tail (B n : Nat) (s : Nat→Nat)
    (smaller : ∀i, i<n→s (i+1)<s i)
    (balance : ∀i, i<n→2*s (i+1)≤s i+B) :
    2^n*s n ≤ 2^(B+1)*s 0 := by
  have decay : ∀j, j≤n→2^j*weight B (s j)≤weight B (s 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have f:=weight_halves (smaller j (by omega)) (balance j (by omega))
      exact (show 2^(j+1)*weight B (s (j+1))≤2^j*weight B (s j) by
        simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left (2^j) f).trans (ih (by omega))
  exact (Nat.mul_le_mul_left _ (weight_lower B (s n))).trans
    ((decay n (Nat.le_refl _)).trans (weight_upper B (s 0)))


/-- At every strict size change at least a 1/(B+2) fraction vanishes. -/
theorem weighted_shrink {B s t : Nat} (less : t<s) (balance : 2*t≤s+B) :
    (B+2)*t≤(B+1)*s := by
  by_cases short : s≤B+2
  · have cut:=Nat.mul_le_mul_left (B+2) (show t+1≤s by omega)
    nlinarith only [cut,short]
  · have cut:=Nat.mul_le_mul_left (B+2) balance
    have fee:=Nat.mul_le_mul_left B (show B+2≤s by omega)
    nlinarith only [cut,fee]

theorem productive_moment (B n a : Nat) (s : Nat→Nat)
    (smaller : ∀i, i+1<n→s (i+1)<s i)
    (balance : ∀i, i+1<n→2*s (i+1)≤s i+B) :
    ∑i∈Finset.range n, ((a+i+1)*s i) ≤ (a+B+2)*((B+2)*s 0) := by
  induction n generalizing a s with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp
      have small:=Nat.mul_le_mul_right (s 0) (show a+1≤a+B+2 by omega)
      have big:=Nat.mul_le_mul_left (a+B+2) (Nat.mul_le_mul_right (s 0) (show 1≤B+2 by omega))
      simpa using small.trans (by simpa using big)
    | succ n =>
      have tail:=ih (a+1) (fun i=>s (i+1)) (fun i hi=>smaller (i+1) (by omega))
        (fun i hi=>balance (i+1) (by omega))
      have cut:=weighted_shrink (smaller 0 (by omega)) (balance 0 (by omega))
      have scale:=Nat.mul_le_mul_left (a+1+B+2) cut
      rw [Finset.sum_range_succ']
      have terms (i : Nat) : a+(i+1)+1=(a+1)+i+1 := by omega
      simp only [terms,Nat.zero_add,Nat.add_zero] at *
      nlinarith only [tail,scale]

/-- The zero-offset productive age budget has a quadratic defect constant. -/
theorem productive_age_quadratic (B n : Nat) (s : Nat→Nat)
    (smaller : ∀i, i+1<n→s (i+1)<s i)
    (balance : ∀i, i+1<n→2*s (i+1)≤s i+B) :
    ∑i∈Finset.range n, ((i+1)*s i) ≤ (B+2)^2*s 0 := by
  simpa [pow_two,Nat.mul_assoc] using productive_moment B n 0 s smaller balance

end SplayDefect
