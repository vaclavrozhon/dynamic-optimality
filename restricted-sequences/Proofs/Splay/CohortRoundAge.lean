import Splay.CohortBudgetActual
import Splay.CohortResidency
import Splay.AllAgeInventory

/-! The age of a real resident observation counts strictly earlier, physical
multi-member active rounds of that same release. -/
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical
variable {H : Trace}

def earlierActiveRounds (o : H.ResidentObservation) : Nat :=
  let F:=track H o.left.donor o.left.valid (receipt_donor_pop o.left)
  (F.dates.toFinset.filter (·<o.row)).card

theorem earlierActiveRounds_eq (o : H.ResidentObservation) {p : Nat} (donor : o.left.donor=p)
    (v : p<H.n) (pop : H.op p=.pop p) : earlierActiveRounds o =
      ((track H p v pop).dates.toFinset.filter (·<o.row)).card := by
  subst p; rfl

theorem observed_members (o : H.ResidentObservation) {p : Nat} (donor : o.left.donor=p)
    (v : p<H.n) (pop : H.op p=.pop p) :
    let F:=track H p v pop
    o.left.target∈F.members o.row ∧ o.right.target∈F.members o.row ∧ o.row∈F.dates := by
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
  refine ⟨c,z,F.mem_dates.mpr ⟨o.row_lt_bound,by have := o.leftLive.1; omega,num,o.pop,_,c,path.1⟩⟩

theorem earlier_round_rank_strict {D : Finset Nat} {u v : Nat}
    (present : u∈D) (lt : u<v) :
    (D.filter (·<u)).card<(D.filter (·<v)).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (by
    intro t m
    obtain ⟨td,tu⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨td,Nat.lt_trans tu lt⟩)).mpr
  exact ⟨u,Finset.mem_filter.mpr ⟨present,lt⟩,by simp⟩

theorem age_row_strict (o q : H.ResidentObservation) (donor : o.left.donor=q.left.donor)
    (rows : o.row<q.row) : earlierActiveRounds o < earlierActiveRounds q := by
  let p:=q.left.donor
  have pop:=receipt_donor_pop q.left
  rw [earlierActiveRounds_eq o donor q.left.valid pop,earlierActiveRounds_eq q rfl q.left.valid pop]
  apply earlier_round_rank_strict _ rows
  exact List.mem_toFinset.mpr (observed_members o donor _ pop).2.2

theorem age_row_unique (o q : H.ResidentObservation) (donor : o.left.donor=q.left.donor)
    (same : earlierActiveRounds o=earlierActiveRounds q) : o.row=q.row := by
  rcases Nat.lt_trichotomy o.row q.row with lt|eq|gt
  · have:=age_row_strict o q donor lt; omega
  · exact eq
  · have:=age_row_strict q o donor.symm gt; omega

end
end DequeSplay.Cohort
