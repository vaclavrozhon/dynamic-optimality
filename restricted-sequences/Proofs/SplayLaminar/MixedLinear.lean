import SplayLaminar.MixedLossAbsorb
import SplayLaminar.MixedRawBound
import SplayLaminar.MixedFineLinear
import SplayLaminar.MixedMarkSum

/-! Native path visits for ordinary bottom-up Splay. The query tree may
choose the order of its two children separately at every internal node. -/
namespace SplayLaminar.Mixed.Execution
open Finset
noncomputable section

theorem linear : ∃ C : Nat, 0 < C ∧ ∀ H : Execution,
    H.rowCost H.allRows ≤ C*H.dates := by
  obtain ⟨D, cells⟩ := fine_sum 96
  refine ⟨404+2048*2049+D, by omega, fun H => ?_⟩
  exact Mixed.absorb _ _ _ _ _ D H.cost_of_loss_receipts
    (Geometric.raw_bound H 16 (by decide)) (cells H) (Geometric.mark_sum H 2048 (by decide))

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.linear
