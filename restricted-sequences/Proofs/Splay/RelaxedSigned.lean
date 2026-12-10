import Splay.RelaxedSignedPhysical
import Splay.RelaxedCohortDescent

/-! Uniform small signed variation for the full physical account,
with any fixed number of unmatched nonsource positions per pop. -/
namespace DequeSplay.Relaxed.Trace
open CohortBudget

theorem encounter_active_small {κ : Nat} :
    Small (fun H : Trace κ =>H.cohortAccount.activeDescents)
      (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input) := by
  apply encounter_active_small_of_bill
  intro H
  exact Cohort.genuine_descents H H.cohortAccount.height

end DequeSplay.Relaxed.Trace
