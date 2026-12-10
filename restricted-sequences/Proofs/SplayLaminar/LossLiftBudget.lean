import Mathlib

/-! An integer absorption bound for loss tables lifted to parent pieces.
No random variables or division are needed.  A level-i sampler has
denominator k * 16^i, and that level has at most population / 1024^i
columns. The inequalities also apply to an execution with extra wins. -/
namespace SplayLossLift
open Finset

theorem parent_budget (levels population wins k columnFee : ℕ)
    (marks columns : ℕ → ℕ)
    (density : ∀ i < levels, 1024^i * columns i ≤ population)
    (lift : ∀ i < levels, (k*16^i)*marks i ≤
      4*(k*16^i)*(∑ j ∈ Ico (i+1) levels, marks j) +
      (k*16^i)*(1+columnFee*(k*16^i))*columns i + wins) :
    k*(∑ i ∈ range levels, marks i) ≤
      2*k*(1+columnFee*k)*population + 2*wins := by
  let B := k*(1+columnFee*k)*population
  let tail := fun i => ∑ j ∈ Ico i levels, marks j
  have bounds : ∀ t, t ≤ levels →
      k*16^(levels-t)*tail (levels-t) ≤ 2*B+2*wins := by
    intro t
    induction t with
    | zero => simp [tail]
    | succ t ih =>
      intro ht
      let i := levels - (t+1)
      have next : i+1 = levels-t := by dsimp [i]; omega
      have valid : i < levels := by dsimp [i]; omega
      have big := ih (by omega : t ≤ levels)
      rw [← next, pow_succ] at big
      have split : tail i = marks i + tail (i+1) :=
        Finset.sum_eq_sum_Ico_succ_bot valid marks
      have step := lift i valid
      change _ ≤ 4*(k*16^i)*tail (i+1) + _ + wins at step
      have sq : (16:ℕ)^i * 16^i ≤ 1024^i := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
      have linear : 16^i ≤ 1024^i := Nat.pow_le_pow_left (by decide) _
      have dense := density i valid
      have cost : (k*16^i)*(1+columnFee*(k*16^i))*columns i ≤ B := calc
        _ = k*(16^i*columns i) +
            (k*columnFee*k)*((16^i*16^i)*columns i) := by ring
        _ ≤ k*population + (k*columnFee*k)*population := by
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ linear).trans dense))
            (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ sq).trans dense))
        _ = B := by dsimp [B]; ring
      have part : 5*((k*16^i)*tail (i+1)) ≤ B+wins := by
        have scale : (k*(16^i*16))*tail (i+1) = 16*((k*16^i)*tail (i+1)) := by ring
        rw [scale] at big
        omega
      change k*16^i*tail i ≤ _
      rw [split, Nat.mul_add]
      rw [Nat.mul_assoc 4 (k*16^i) (tail (i+1))] at step
      omega
  have h := bounds levels le_rfl
  simpa [tail, B, Nat.Ico_zero_eq_range, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

end SplayLossLift
