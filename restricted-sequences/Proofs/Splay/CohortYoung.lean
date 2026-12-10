import Splay.CohortYoungWindow
import Splay.CohortExitPrefix
import Splay.CohortBudgetCanonical

/-! The actual owner transitions with a genuine persistent internal
matching in their donor's first a active rounds. -/
namespace DequeSplay.Cohort
open CohortBudget
noncomputable section
open Classical

def Young (H : Trace) (a : Nat) (q : OwnerStep) : Prop :=
  ∃(v:q.old<H.n) (pop:H.op q.old=.pop q.old),
    ∃t∈(track H q.old v pop).earlyDates a,
      (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary

def youngSteps (H : Trace) (a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (Young H a q))

def olderSteps (H : Trace) (a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (¬Young H a q))

end
end DequeSplay.Cohort
