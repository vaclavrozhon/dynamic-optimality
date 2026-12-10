import Splay.RelaxedCohortRounds
import Splay.CohortRoundAge
/-! The age of a real resident observation counts strictly earlier, physical
multi-member active rounds of that same release. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest
noncomputable section
open Classical
variable {H : Trace κ}

def productiveAge (o : H.ResidentObservation) : Nat :=
  let F:=track H o.left.donor o.left.valid (receipt_donor_pop o.left)
  (F.dates.toFinset.filter (·<o.row)).card

def productiveObs (H : Trace κ) := H.observationPool.filter (fun o=>
  o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).dates)

theorem productive_mem (o : H.ResidentObservation) : o∈productiveObs H ↔
    o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).dates := by
  simp [productiveObs,Trace.observationPool]

theorem productive_dates (o : H.ResidentObservation) (po : o∈productiveObs H)
    {p : Nat} (donor : o.left.donor=p) (v : p<H.n) (pop : H.op p=.pop p) :
    o.row∈(track H p v pop).dates := by
  subst p; exact (productive_mem o).mp po

theorem productiveAge_eq (o : H.ResidentObservation) {p : Nat} (donor : o.left.donor=p)
    (v : p<H.n) (pop : H.op p=.pop p) : productiveAge o =
      ((track H p v pop).dates.toFinset.filter (·<o.row)).card := by
  subst p; rfl

theorem observed_members (o : H.ResidentObservation) {p : Nat} (donor : o.left.donor=p)
    (v : p<H.n) (pop : H.op p=.pop p) :
    let F:=track H p v pop
    o.left.target∈F.members o.row ∧ o.right.target∈F.members o.row ∧ 2≤(F.members o.row).length := by
  let F:=track H p v pop
  have member (r : H.Receipt) (own : r.donor=p) (atRow : r.residentAt o.row)
      (root : r.target∈(H.atTime o.row).roots) : r.target∈F.members o.row := by
    have seedmem : r.target∈names H r.donor r.donor :=
      List.mem_map.mpr ⟨(r.acquire,r.target),receipt_mem r,rfl⟩
    apply F.kept_of_clean (u:=p+1) (by omega) (by have := atRow.1; omega) atRow.2.1
      (H.live_before_death atRow.2.1 (root_mem root))
    · rw [F.initial]; simpa only [←own] using seedmem
    · intro t lo hi; exact atRow.2.2 _ (by omega) hi
  have path:=o.adjacent.interior (H.ordered _ o.leftLive.2.1)
  have c:=member o.left donor o.leftLive path.1
  have z:=member o.right (o.sameDonor.symm.trans donor) o.rightLive path.2.1
  have num : 2≤(F.members o.row).length := by
    cases e : F.members o.row with
    | nil => simp [e] at c
    | cons a as =>
      cases as with
      | nil =>
        have ce : o.left.target=a := by simpa only [e,List.mem_singleton] using c
        have ze : o.right.target=a := by simpa only [e,List.mem_singleton] using z
        have lt:=o.ordered; omega
      | cons b bs => simp
  exact ⟨c,z,num⟩

theorem age_row_strict (o q : H.ResidentObservation) (po : o∈productiveObs H) (donor : o.left.donor=q.left.donor)
    (rows : o.row<q.row) : productiveAge o < productiveAge q := by
  let p:=q.left.donor
  have pop:=receipt_donor_pop q.left
  rw [productiveAge_eq o donor q.left.valid pop,productiveAge_eq q rfl q.left.valid pop]
  apply DequeSplay.Cohort.earlier_round_rank_strict _ rows
  apply List.mem_toFinset.mpr
  exact productive_dates o po donor _ pop

theorem age_row_unique (o q : H.ResidentObservation) (po : o∈productiveObs H) (pq : q∈productiveObs H) (donor : o.left.donor=q.left.donor)
    (same : productiveAge o=productiveAge q) : o.row=q.row := by
  rcases Nat.lt_trichotomy o.row q.row with lt|eq|gt
  · have:=age_row_strict o q po donor lt; omega
  · exact eq
  · have:=age_row_strict q o pq donor.symm gt; omega

end
end DequeSplay.Relaxed.Cohort
