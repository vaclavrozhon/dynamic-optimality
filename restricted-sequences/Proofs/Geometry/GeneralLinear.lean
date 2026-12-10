import Audits.Epochs
import Geometry.NormalizedExecution
import Geometry.TwoShore

/-! The linear bound for geometric Greedy with arbitrary starting heights
and an arbitrary legal sequence of deque operations, including repeated
key coordinates. The point-set theorem counts the true rectangle marks. -/

namespace DequeGeometry

def epochCoefficient : Nat := 37 * (2 * DequeArm.Arm.scanCoefficient + 1)

def dequeCoefficient : Nat := 9 * epochCoefficient + 8

theorem epoch_linear : DequeEpoch.LocalBound epochCoefficient :=
  DequeTwoShore.arbitrary_epoch _ DequeTwoShore.normalized_bound

private theorem combine (n m : Nat) :
    epochCoefficient*n + (9*epochCoefficient+8)*m ≤ dequeCoefficient*(n+m) := by
  have le : epochCoefficient≤dequeCoefficient := by unfold dequeCoefficient; omega
  have scale := Nat.mul_le_mul_right n le
  rw [Nat.mul_add]
  change _ ≤ dequeCoefficient*n + (9*epochCoefficient+8)*m
  omega

/-- On the executable height model the only premises are a fresh time
for each step and the legality of the requested pops. All initial
height lists, including ties, are covered. -/
theorem deque_height_cost (xs : List Int) (p : DequeHeights.Program)
    (fresh : DequeHeights.Fresh xs p) (legal : DequeReduction.Legal xs p) :
    DequeHeights.heightRunCost xs p ≤ dequeCoefficient*(xs.length+p.length) :=
  Nat.le_trans (DequeEpoch.arbitrary_height_cost _ epoch_linear xs p fresh legal) (combine ..)

/-- Total geometric Greedy cost on an arbitrary deque history, including
both insertion and deletion of either endpoint. `Dictionary` identifies
the initially live keys and their order; `Trace` specifies the true
historical rectangle rule and its cost. -/
theorem linear_deque {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {p : DequeHeights.Program} {cost : Nat}
    (trace : Trace qualified H n xs p cost) (dict : Dictionary H n xs) :
    cost ≤ dequeCoefficient*(xs.length+p.length) :=
  Nat.le_trans (geometric_cost_of_local _ epoch_linear trace dict) (combine ..)

/-- Every actual touched point, listed exactly once. Only the input length
and initial dictionary size occur on the right-hand side. -/
theorem linear_deque_points {qualified : Bool} {H : History} {n : Nat} {xs : List Int}
    {p : DequeHeights.Program} {cost : Nat}
    (trace : Trace qualified H n xs p cost) (dict : Dictionary H n xs) :
    ∃ points : List (Nat × Int), points.Nodup ∧
      points.length ≤ dequeCoefficient*(xs.length+p.length) ∧
      ∀ j z, (j,z)∈points ↔ n≤j ∧ j<n+p.length ∧ H.mark z j := by
  obtain ⟨points,distinct,length,exactly⟩ := trace.mark_cardinality dict
  exact ⟨points,distinct,length ▸ linear_deque trace dict,exactly⟩

end DequeGeometry
