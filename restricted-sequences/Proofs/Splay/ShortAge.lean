import Splay.ShortObservation
import Splay.SummableLag

/-! On any earlier visible date, the member which departs at an observation
can be charged on one of its two incident sides. -/
namespace DequeSplay.Relaxed.Trace
open Forest Finset
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical

namespace Receipt
theorem track_member (e : H.Receipt) {p t : Nat} (ed : e.donor=p) (v : p<H.n)
    (pop : H.op p=.pop p) (re : e.residentAt t) (future : t≤e.target) :
    e.target∈(Cohort.track H p v pop).members t := by
  let F:=Cohort.track H p v pop
  have seed : e.target∈Cohort.names H e.donor e.donor :=
    List.mem_map.mpr ⟨(e.acquire,e.target),Cohort.receipt_mem e,rfl⟩
  apply F.kept_of_clean (u:=p+1) le_rfl (by have:=re.1;omega) re.2.1 future
  · rw [F.initial]; simpa only [←ed] using seed
  · intro j lo hi; exact re.2.2 _ (by omega) hi

theorem root_of_visible (e : H.Receipt) {s t : Nat} (st : s≤t) (visible : s∈H.allVisible e.donor)
    (resident : e.residentAt t) (root : e.target∈(H.atTime t).roots) :
    e.target∈(H.atTime s).roots := by
  obtain ⟨sv,_,a,b,ad,bd,ar,_,_,aRoot,_⟩:=Finset.mem_filter.mp visible
  let F:=Cohort.track H e.donor e.valid (Cohort.receipt_donor_pop e)
  have es : e.donor<s:=ad ▸ ar.1
  have valid : s<H.n:=Finset.mem_range.mp sv
  have em : e.target∈F.members s:=e.track_member rfl _ _ (e.resident_before resident es st)
    (st.trans (H.live_before_death resident.2.1 (root_mem root)))
  have am : a.target∈F.members s:=a.track_member ad _ _ ar (H.live_before_death ar.2.1 (root_mem aRoot))
  cases F.placed s es valid.le with
  | active pre post eq => simp [eq,em]
  | parked p K pre post below eq =>
    exact (root_not_below (H.ordered _ valid.le) below (root_mem (by rw [eq];simp [am])) aRoot).elim
end Receipt

namespace ShortObservation
def onLeft (o : H.ShortObservation) : Bool := decide (∃p,H.Capture o.row p o.left.target)
def departure (o : H.ShortObservation) : H.Receipt := if o.onLeft then o.left else o.right

theorem departure_facts (o : H.ShortObservation) :
    o.departure.donor=o.left.donor ∧ o.departure.residentAt o.row ∧
    o.departure.target∈(H.atTime o.row).roots ∧ ∃p,H.Capture o.row p o.departure.target := by
  by_cases l : ∃p,H.Capture o.row p o.left.target
  · simp only [departure,onLeft,decide_eq_true l,ite_true]
    exact ⟨True.intro,o.leftLive,o.roots.1,l⟩
  · have r:=o.loss.resolve_left l
    simp only [departure,onLeft,decide_eq_false l,Bool.false_eq_true,ite_false]
    exact ⟨o.sameDonor.symm,o.rightLive,o.roots.2,r⟩

theorem unique_departure (a b : H.ShortObservation) (e : a.departure=b.departure) (side : a.onLeft=b.onLeft) : a=b := by
  obtain ⟨_,ar,_,p,pa⟩:=a.departure_facts
  obtain ⟨_,br,_,q,pb⟩:=b.departure_facts
  have tm : a.row=b.row := by
    rcases lt_trichotomy a.row b.row with lt|eq|gt
    · exact ((br.2.2 a.row (e ▸ ar.1) lt).2 p (e ▸ pa)).elim
    · exact eq
    · exact ((ar.2.2 b.row (e ▸ br.1) gt).2 q (e ▸ pb)).elim
  have nm:=congrArg Receipt.target e
  cases wa : a.onLeft
  · apply a.right_row_unique b _ tm
    simpa [departure,wa,←side] using nm
  · apply a.left_row_unique b _ tm
    simpa [departure,wa,←side] using nm

def charges (o : H.ShortObservation) (t : Nat) : Prop :=
  t∈H.allVisible o.left.donor ∧ t≤o.row

theorem charge_size (o : H.ShortObservation) :
    1+o.age=((range H.n).filter o.charges).card := by
  let past:=(H.allVisible o.left.donor).filter (·<o.row)
  have split : (range H.n).filter o.charges=insert o.row past := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,past,charges]
    constructor
    · rintro ⟨_,v,le⟩; exact le.eq_or_lt.imp id (fun lt=>⟨v,lt⟩)
    · rintro (rfl|⟨inside,lt⟩)
      · exact ⟨o.valid,o.visible,le_rfl⟩
      · exact ⟨lt.trans o.valid,inside,lt.le⟩
  have fresh : o.row∉past:=by simp [past]
  rw [split,Finset.card_insert_of_notMem fresh,Nat.add_comm]
  rfl

theorem charge_row (H : Trace κ) (t : Nat) :
    (H.shortPool.filter (fun o=>o.charges t)).card ≤ 2*Summable.paidRowsize H t := by
  let E:= H.shortPool.filter (fun o=>o.charges t)
  by_cases empty : H.pairs t=[]
  · have no : E=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o mem
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp mem).2.1).2.1 empty
    change E.card≤_
    simp [no]
  let target := (H.atTime t).roots.toFinset ×ˢ (Finset.univ : Finset Bool)
  have facts (o : H.ShortObservation) (m : o∈E) : o.departure.residentAt t ∧
      o.departure.target∈(H.atTime t).roots := by
    obtain ⟨_,clock,lt⟩:=Finset.mem_filter.mp m
    obtain ⟨donor,res,root,_⟩:=o.departure_facts
    have v : t∈H.allVisible o.departure.donor := donor ▸ clock
    obtain ⟨_,_,a,_,ad,_,ar,_⟩:=Finset.mem_filter.mp v
    exact ⟨o.departure.resident_before res (ad ▸ ar.1) lt,o.departure.root_of_visible lt v res root⟩
  have inc : E.card≤target.card := by
    apply Finset.card_le_card_of_injOn (fun o=>(o.departure.target,o.onLeft))
    · intro o m
      exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (facts o m).2,Finset.mem_univ _⟩
    · intro o m q n eq
      obtain ⟨s,side⟩:=Prod.ext_iff.mp eq
      have d:=o.departure.resident_donor_unique q.departure s (facts o m).1 (facts q n).1
      exact o.unique_departure q (o.departure.same_pair q.departure d s) side
  have bound:=(List.toFinset_card_le (H.atTime t).roots)
  simpa [target,Summable.paidRowsize,empty,Nat.mul_comm] using
    inc.trans (show target.card≤2*(H.atTime t).roots.length by simp [target,Nat.mul_comm];exact bound)

theorem age_mass (H : Trace κ) :
    (∑o∈H.shortPool,(1+o.age))≤2*Summable.volume H := by
  simp_rw [charge_size,Finset.card_filter]
  rw [Finset.sum_comm,Summable.volume,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  simpa only [Finset.card_filter] using charge_row H t

end ShortObservation
end
end DequeSplay.Relaxed.Trace
