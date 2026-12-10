import Splay.ShortAge
import Splay.RelaxedCohortObserve

/-! Open spans between successive matched endpoints of simultaneous
resident blocks are disjoint, including spans owned by different donors. -/
namespace DequeSplay.Relaxed.Trace
open Forest Finset
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical
namespace ShortObservation

theorem buffer_resident (o : H.ShortObservation) {z : Nat} (zm : z∈o.buffer) :
    ∃e:H.Receipt,e.donor=o.left.donor ∧ e.target=z ∧ e.residentAt o.row := by
  change z∈(H.atTime o.row).roots.filter _ at zm
  obtain ⟨zr,range⟩:=List.mem_filter.mp zm
  obtain ⟨lz,zu⟩ : o.left.target<z ∧ z<o.right.target := of_decide_eq_true range
  let F:=Cohort.track H o.left.donor o.left.valid (Cohort.receipt_donor_pop o.left)
  have lm : o.left.target∈F.members o.row :=o.left.track_member rfl _ _ o.leftLive
    (H.live_before_death o.valid.le (root_mem o.roots.1))
  have rm : o.right.target∈F.members o.row :=o.right.track_member o.sameDonor.symm _ _ o.rightLive
    (H.live_before_death o.valid.le (root_mem o.roots.2))
  apply F.resident_receipt o.leftLive.1 o.valid.le
  cases F.placed o.row o.leftLive.1 o.valid.le with
  | parked p K pre post below eq =>
    exact (root_not_below (H.ordered _ o.valid.le) below (root_mem (by rw [eq];simp [lm])) o.roots.1).elim
  | active pre post eq =>
    have ord:=DequeSplay.Cohort.roots_sorted (H.ordered _ o.valid.le)
    rw [eq] at ord zr
    have a:=List.pairwise_append.mp ord
    rcases List.mem_append.mp zr with before|after
    · rcases List.mem_append.mp before with left|inside
      · exact (lt_asymm lz ((List.pairwise_append.mp a.1).2.2 z left _ lm)).elim
      · exact inside
    · exact (lt_asymm zu (a.2.2 _ (List.mem_append_right _ rm) z after)).elim

theorem buffer_row_unique (a b : H.ShortObservation) {z : Nat} (row : a.row=b.row)
    (za : z∈a.buffer) (zb : z∈b.buffer) : a=b := by
  obtain ⟨e,ed,ez,er⟩:=a.buffer_resident za
  obtain ⟨f,fd,fz,fr⟩:=b.buffer_resident zb
  have d:=ed.symm.trans ((e.resident_donor_unique f (ez.trans fz.symm) er (row ▸ fr)).trans fd)
  have al:=a.buffered.buffer_between za
  have bl:=b.buffered.buffer_between zb
  change a.left.target<z ∧ z<a.right.target at al
  change b.left.target<z ∧ z<b.right.target at bl
  apply a.left_row_unique b _ row
  rcases lt_trichotomy a.left.target b.left.target with lt|eq|gt
  · exact (a.nextEnd _ lt (bl.1.trans al.2) (by simpa only [d,row] using b.leftEnd)).elim
  · exact eq
  · exact (b.nextEnd _ gt (al.1.trans bl.2) (by simpa only [←d,←row] using a.leftEnd)).elim

theorem buffer_row (H : Trace κ) (t : Nat) :
    (∑o∈H.shortPool.filter (fun o=>o.row=t), o.buffer.length) ≤ Summable.paidRowsize H t := by
  let E:=H.shortPool.filter (fun o=>o.row=t)
  have nd (o : H.ShortObservation) : o.buffer.Nodup :=
    ((DequeSplay.Cohort.roots_sorted (H.ordered o.row o.valid.le)).imp Nat.ne_of_lt).filter _
  have apart : (↑E : Set H.ShortObservation).PairwiseDisjoint (fun o=>o.buffer.toFinset) := by
    intro a ma b mb ne
    apply Finset.disjoint_left.mpr
    intro z za zb
    exact ne (a.buffer_row_unique b ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)
      (List.mem_toFinset.mp za) (List.mem_toFinset.mp zb))
  change (∑o∈E,o.buffer.length)≤_
  simp_rw [←List.toFinset_card_of_nodup (nd _)]
  rw [←Finset.card_biUnion apart]
  by_cases empty : H.pairs t=[]
  · have enil : E=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o mem; exact o.paid ((Finset.mem_filter.mp mem).2 ▸ empty)
    simp [enil]
  · have sub : E.biUnion (fun o=>o.buffer.toFinset)⊆(H.atTime t).roots.toFinset := by
      intro z zm
      obtain ⟨o,om,mem⟩:=Finset.mem_biUnion.mp zm
      have i:=List.mem_toFinset.mp mem
      change z∈(H.atTime o.row).roots.filter _ at i
      exact List.mem_toFinset.mpr ((Finset.mem_filter.mp om).2 ▸ (List.mem_filter.mp i).1)
    exact (Finset.card_le_card sub).trans (by simpa [Summable.paidRowsize,empty] using List.toFinset_card_le (H.atTime t).roots)

theorem buffer_mass (H : Trace κ) :
    (∑o∈H.shortPool,o.buffer.length) ≤ Summable.volume H := by
  have eq : (∑ t∈range H.n,∑o∈H.shortPool.filter (fun o=>o.row=t),o.buffer.length)=
      ∑o∈H.shortPool,o.buffer.length := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    simp [o.valid]
  rw [←eq]
  exact Finset.sum_le_sum (fun t _=>buffer_row H t)

end ShortObservation
end
end DequeSplay.Relaxed.Trace
