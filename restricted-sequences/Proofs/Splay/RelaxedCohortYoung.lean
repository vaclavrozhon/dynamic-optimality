import Splay.RelaxedCohortYoungWindow
import Splay.RelaxedColumns
/-! The actual owner transitions with a genuine persistent internal
matching in their donor's first a active rounds. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
noncomputable section
open Classical

def Young (H : Trace κ) (a : Nat) (q : OwnerStep) : Prop :=
  ∃(v:q.old<H.n) (pop:H.op q.old=.pop q.old),
    ∃t∈(track H q.old v pop).earlyDates a,
      (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary

def youngSteps (H : Trace κ) (a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (Young H a q))

def olderSteps (H : Trace κ) (a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (¬Young H a q))

end
end DequeSplay.Relaxed.Cohort
