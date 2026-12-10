import SplayLaminar.MixedHistoryBudget
import SplayLaminar.MixedCalendar

/-! Historical frames for every ordinary splay in a root-first depth-first
traversal with its own left/right order at each original input node. -/
namespace SplayLaminar.Mixed.Execution

theorem historical_nineteen (H : Execution) :
    H.historical H.allRows ≤ 19 * H.dates :=
  H.historical_from_calendar H.calendar (fun _ _ _ old => H.old_exterior old)

end SplayLaminar.Mixed.Execution

#print axioms SplayLaminar.Mixed.Execution.historical_nineteen
