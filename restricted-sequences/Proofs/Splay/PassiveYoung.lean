import Splay.PassiveWindow
import Splay.RelaxedColumns
/-! The actual owner transitions with a genuine persistent internal
matching in their donor's first a active rounds. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
noncomputable section
open Classical

def PaidYoung (H : Trace κ) (w a : Nat) (q : OwnerStep) : Prop :=
  ∃(v:q.old<H.n) (pop:H.op q.old=.pop q.old),
    ∃t∈(track H q.old v pop).paidEarly w a,
      (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary

def paidYoungSteps (H : Trace κ) (w a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (PaidYoung H w a q))

def paidOlderSteps (H : Trace κ) (w a : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (¬PaidYoung H w a q))

end
end DequeSplay.Relaxed.Cohort
