import SplaySplit.PerturbedRawLocal

/-! The full native raw-loss estimate. Every term refers to the same
literal split plan, with no physical calendar assumptions remaining. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
namespace CompletePlan

theorem global_raw_budget {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (q : Nat) (positive : 0 < q) :
    q * plan.lossCount ≤ q * T.num_nodes + 6 * q * plan.geometricFine +
      4 * q * q * plan.parentTableSize bst + plan.visitVolume := by
  have rowPrice := RawCalendar.external_rows plan bst
  have columnPrice := RawCalendar.external_columns plan bst
  have external := (RawCalendar.external_estimate plan bst q positive).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (2*q) rowPrice)
      (Nat.mul_le_mul_left (2*(q*q)) columnPrice)) plan.visitVolume)
  have total := Nat.mul_le_mul_left q (RawCalendar.raw_partition plan bst)
  rw [Nat.mul_add, Nat.mul_add] at total
  calc
    q * plan.lossCount ≤ _ := total
    _ ≤ q * (2 * plan.geometricFine) + q * T.num_nodes +
        (2 * q * (2 * plan.geometricFine) +
          2 * (q*q) * (2 * plan.parentTableSize bst) + plan.visitVolume) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left q (RawCalendar.local_card plan bst))
        (Nat.mul_le_mul_left q (RawCalendar.retained_card plan bst))) external
    _ = _ := by ring

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.global_raw_budget
