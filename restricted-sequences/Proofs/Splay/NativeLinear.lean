import Splay.CohortNativeLinear
import Splay.CohortAllExits
import Splay.CohortYoungCover

/-! Linear total pairing work on every finite, clocked physical Splay trace. -/
namespace DequeSplay.Trace

theorem native_linear : ∃ C : Nat, ∀ H : Trace, H.cost ≤ C*H.n :=
  native_of_exit_covers 3 3 (fun H=>Cohort.physical_all H 3 (by decide)) Cohort.young_covered

end DequeSplay.Trace
