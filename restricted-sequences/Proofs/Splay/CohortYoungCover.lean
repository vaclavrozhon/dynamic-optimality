import Splay.CohortYoungRemainder
import Splay.CohortYoungSisters
import Splay.CohortNativeLinear

/-! Every actual owner step belongs either to the first matching rounds
or to the charged exceptional and surviving inventory. The early steps
carry their actual raw current and sister pairs with finite multiplicity. -/
namespace DequeSplay.Cohort
open CohortBudget

theorem young_covered (H : Trace) : H.YoungCovered 3 := by
  classical
  intro a
  refine ⟨youngSteps H a,olderSteps H a,?_,?_,young_sisters H a,?_⟩
  · have coverage := (List.filter_append_perm (fun q=>decide (Young H a q)) (steps H.ownerColumns)).symm
    simpa [youngSteps,olderSteps] using coverage.subperm
  · exact ((List.filter_sublist ..).map OwnerStep.current).subperm.trans H.current_subperm
  · have sum := older_length H a
    rw [H.account_work] at sum
    exact sum.trans (Nat.add_le_add_right (by nlinarith) _)

end DequeSplay.Cohort
