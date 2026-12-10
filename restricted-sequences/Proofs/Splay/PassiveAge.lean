import Splay.PassiveRounds
import Splay.RelaxedCohortAge
import Splay.CohortRoundAge
/-! The age of a real resident observation counts strictly earlier, physical
multi-member active rounds of that same release. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest
noncomputable section
open Classical
variable {H : Trace κ}

def paidAge (o : H.ResidentObservation) : Nat :=
  let F:=track H o.left.donor o.left.valid (receipt_donor_pop o.left)
  (F.paidDates.toFinset.filter (·<o.row)).card

def paidObs (H : Trace κ) := H.observationPool.filter (fun o=>
  o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).paidDates)

theorem paidObs_mem (o : H.ResidentObservation) : o∈paidObs H ↔
    o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).paidDates := by
  simp [paidObs,Trace.observationPool]

theorem paidObs_dates (o : H.ResidentObservation) (po : o∈paidObs H)
    {p : Nat} (donor : o.left.donor=p) (v : p<H.n) (pop : H.op p=.pop p) :
    o.row∈(track H p v pop).paidDates := by
  subst p; exact (paidObs_mem o).mp po

theorem paidAge_eq (o : H.ResidentObservation) {p : Nat} (donor : o.left.donor=p)
    (v : p<H.n) (pop : H.op p=.pop p) : paidAge o =
      ((track H p v pop).paidDates.toFinset.filter (·<o.row)).card := by
  subst p; rfl

theorem paid_age_strict (o q : H.ResidentObservation) (po : o∈paidObs H) (donor : o.left.donor=q.left.donor)
    (rows : o.row<q.row) : paidAge o < paidAge q := by
  let p:=q.left.donor
  have pop:=receipt_donor_pop q.left
  rw [paidAge_eq o donor q.left.valid pop,paidAge_eq q rfl q.left.valid pop]
  apply DequeSplay.Cohort.earlier_round_rank_strict _ rows
  apply List.mem_toFinset.mpr
  exact paidObs_dates o po donor _ pop

theorem paid_age_unique (o q : H.ResidentObservation) (po : o∈paidObs H) (pq : q∈paidObs H) (donor : o.left.donor=q.left.donor)
    (same : paidAge o=paidAge q) : o.row=q.row := by
  rcases Nat.lt_trichotomy o.row q.row with lt|eq|gt
  · have:=paid_age_strict o q po donor lt; omega
  · exact eq
  · have:=paid_age_strict q o pq donor.symm gt; omega

end
end DequeSplay.Relaxed.Cohort
