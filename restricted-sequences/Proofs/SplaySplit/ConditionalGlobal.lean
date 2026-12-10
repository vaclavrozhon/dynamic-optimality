import SplaySplit.GeometricFine
import SplaySplit.PlanExecution
import SplaySplit.AbsorptionArithmetic

/-! Exact remaining global obligations for the Splay split conjecture.
The native volume and fine-cell estimates are theorems on the same plan.
The raw-calendar and parent-table inequalities below are assumptions,
NOT proved endpoints. Thus conditional_linear is not a split solution. -/
namespace SplaySplit
noncomputable section

namespace CompletePlan

def visitVolume {T : Tree} (plan : CompletePlan T) :=
  (plan.rows.map (fun row => row.hits.card)).sum

def lossCount {T : Tree} (plan : CompletePlan T) := (ContactLog.sites plan.rows.get).card

/-- The fine premise is supplied by global_fine_tariff at precision 96.
The last two hypotheses are the remaining unproved counting inequalities.
Keeping its coefficient D symbolic avoids evaluating a noncomputable
choice-defined local constant when instantiating the scalar arithmetic. -/
theorem conditional_linear {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) {D J : Nat}
    (fine : 96 * plan.geometricFine ≤ D * T.num_nodes + plan.visitVolume)
    (raw : 16 * plan.lossCount ≤
      16 * T.num_nodes + 96 * plan.geometricFine + 1024 * J + plan.visitVolume)
    (parents : 4096 * J ≤ (8192 * 8193) * T.num_nodes + 4 * plan.visitVolume) :
    plan.visitVolume ≤ (100 + D + 2048 * 8193) * T.num_nodes := by
  exact absorb_budgets (N := T.num_nodes) (V := plan.visitVolume) (L := plan.lossCount)
    (K := plan.geometricFine) (J := J) (D := D)
    (plan.volume_by_receipts bst) fine raw parents

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.conditional_linear
