import Splay.ActualLag
import Splay.Snapshot

/-! Instantiation of the lag incidence identity with literal unchanged
donor and target generations on the upper candidate's earlier winning row. -/
namespace DequeSplay.Trace

theorem actual_lag_via_cut (H : Trace) (receipts : Finset H.Receipt) (B : ℕ)
    (tariff : ∀ u, u<H.n → H.cutCost u ≤ B*(H.atTime u).roots.length) :
    (∑ e∈receipts,e.trueLag) ≤ (2*B)*(H.cost+H.n) := by
  apply true_lag_moment_of_snapshots H receipts H.cutPairs B
  · intro e _ u row
    obtain ⟨_,early,late,z,won⟩ := e.lagRows_iff.mp row
    exact lag_pair_paid e early late won
  · intro u hu _
    exact tariff u hu

end DequeSplay.Trace
