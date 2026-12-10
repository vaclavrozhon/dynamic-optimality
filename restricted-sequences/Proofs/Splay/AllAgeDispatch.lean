import Splay.AllAgeEndpoints
import Splay.NeighborTransfer

/-! A real original observation is classified before any matrix counting.
The only free predicate below is the quantitative short-lag test on a genuine
persistent receipt, which the packing proof later chooses for each level. -/
namespace DequeSplay
open Forest
namespace Trace
namespace ResidentObservation
variable {H : Trace}

def slotEnd (o : H.ResidentObservation) (J : TimeSlabs) := J.upper (J.index o.right.date)

def pairedReceipt (o : H.ResidentObservation) (e : H.Receipt) : Prop :=
  e.donor=o.left.target ∧ e.target=o.right.target ∧ e.acquire=o.row ∧ e.date=o.right.date

def changedMark (o : H.ResidentObservation) (m : H.NeighborMark) : Prop :=
  m.donor=o.left.target ∧ m.target=o.right.target ∧ m.date=o.right.date

def origin (o : H.ResidentObservation) (a : H.NeighborOrigin) : Prop :=
  a.donor=o.left.target ∧ a.target=o.right.target ∧ a.date=o.right.date ∧ a.seen≤o.row

def transfer (o : H.ResidentObservation) (w : H.NeighborTransfer) : Prop :=
  o.origin w.first ∧ ∀r:H.Receipt, r.donor=o.left.target → w.first.seen≤r.acquire →
    r.acquire<w.final.acquire → False

def slabFree (J : TimeSlabs) (e : H.Receipt) : Prop :=
  ∀r:H.Receipt, r.donor=e.donor → J.upper (J.index e.date)<r.acquire →
    r.acquire<e.acquire → False

def unpaired (o : H.ResidentObservation) : Prop :=
  ¬H.Capture o.row o.left.target o.right.target

inductive Good (o : H.ResidentObservation) (J : TimeSlabs)
    (short : H.Receipt→Prop) : Prop where
  | late (late : o.slotEnd J<o.left.acquire) (small : short o.right)
  | paired (held : o.left.acquire≤o.slotEnd J)
      (e : H.Receipt) (receipt : o.pairedReceipt e) (small : short e)
  | changed (held : o.left.acquire≤o.slotEnd J) (exit : o.unpaired)
      (m : H.NeighborMark) (mark : o.changedMark m)
  | last (held : o.left.acquire≤o.slotEnd J) (exit : o.unpaired)
      (a : H.NeighborOrigin) (matchOrigin : o.origin a) (lastName : a.Last)
  | transferred (held : o.left.acquire≤o.slotEnd J) (exit : o.unpaired)
      (w : H.NeighborTransfer) (source : o.transfer w) (ok : slabFree J w.final ∨ short w.final)

inductive Bad (o : H.ResidentObservation) (J : TimeSlabs)
    (short : H.Receipt→Prop) : Prop where
  | late (afterCut : o.slotEnd J<o.left.acquire) (large : ¬short o.right)
  | paired (held : o.left.acquire≤o.slotEnd J)
      (e : H.Receipt) (receipt : o.pairedReceipt e) (large : ¬short e)
  | transferred (held : o.left.acquire≤o.slotEnd J) (exit : o.unpaired)
      (w : H.NeighborTransfer) (source : o.transfer w)
      (early : o.slotEnd J<w.first.seen) (large : ¬short w.final)

theorem transfer_free (o : H.ResidentObservation) (J : TimeSlabs) (w : H.NeighborTransfer)
    (e : o.transfer w) (late : w.first.seen≤o.slotEnd J) : slabFree J w.final := by
  obtain ⟨⟨owner,_,date,_⟩,none⟩ := e
  have monotone := w.lower
  have within : J.index w.first.date ≤ J.index w.final.date :=
    Nat.le_of_not_gt (fun lt=>Nat.not_lt_of_ge monotone (J.time_lt lt))
  have bound : o.slotEnd J ≤ J.upper (J.index w.final.date) := by
    unfold slotEnd
    rw [←date]
    rcases Nat.lt_or_eq_of_le within with lt|same
    · exact Nat.le_trans (J.separates lt) (J.contains _)
    · exact Nat.le_of_eq (congrArg J.upper same)
  intro r d low high
  exact none r (d.trans (w.donor.trans owner)) (by omega) high

/-- A persistent new pair has the same last far stamp as the old tracked
target on this row. An exception at the true far row edge goes to the
separate one-per-active-round endpoint book. -/
theorem paired_or_edge (o : H.ResidentObservation) (a : ¬o.unpaired) :
    (∃e : H.Receipt,o.pairedReceipt e) ∨
      (H.atTime o.row).roots.getLast?=some o.right.target := by
  have pair : H.Capture o.row o.left.target o.right.target := Classical.byContradiction a
  rcases H.capture_receipt_or_margin o.row_lt_bound pair with ⟨e,c,z,t⟩|last
  · left
    have proper : H.Tag o.row o.right.target e.date := by rw [←t,←z]; exact e.tagOnCapture
    exact ⟨e,c,z,t,H.tag_unique proper o.observed_tag⟩
  · exact .inr last

theorem cases_at (o : H.ResidentObservation) (J : TimeSlabs) (short : H.Receipt→Prop) :
    o.Good J short ∨ o.Bad J short ∨
      (¬o.unpaired ∧ (H.atTime o.row).roots.getLast?=some o.right.target) := by
  classical
  by_cases late : o.slotEnd J<o.left.acquire
  · by_cases ok : short o.right
    · exact .inl (.late late ok)
    · exact .inr (.inl (.late late ok))
  have held := Nat.le_of_not_gt late
  by_cases apart : o.unpaired
  · obtain ⟨u,d,z,seen⟩ := H.neighbor_origin o.leftLive.2.1 o.adjacent
    have aligned : (H.atTime o.row).Consecutive u.donor u.target := by rw [d,z]; exact o.adjacent
    have tag : H.Tag o.row u.target o.right.date := by rw [z]; exact o.observed_tag
    rcases u.classify aligned o.leftLive.2.1 tag with same|⟨m,md,mz,mt⟩
    · have source : o.origin u := ⟨d,z,same.symm,seen⟩
      rcases u.last_or_transfer with last|⟨w,sw,none⟩
      · exact .inl (.last held apart u source last)
      · have witness : o.transfer w := by
          constructor
          · rw [sw]; exact source
          · intro r rd vr re
            exact none r (rd.trans d.symm) (sw ▸ vr) re
        by_cases after : w.first.seen≤o.slotEnd J
        · exact .inl (.transferred held apart w witness (.inl (o.transfer_free J w witness after)))
        by_cases small : short w.final
        · exact .inl (.transferred held apart w witness (.inr small))
        · exact .inr (.inl (.transferred held apart w witness (Nat.lt_of_not_ge after) small))
    · exact .inl (.changed held apart m ⟨md.trans d,mz.trans z,mt⟩)
  · rcases o.paired_or_edge apart with ⟨e,receipt⟩|last
    · by_cases ok : short e
      · exact .inl (.paired held e receipt ok)
      · exact .inr (.inl (.paired held e receipt ok))
    · exact .inr (.inr ⟨apart,last⟩)

/-- The last large-lag branch admits only one physical source occurrence
for a specified durable edge, even when the slab partition varies with
the level and the chosen transfer proofs differ. -/
theorem transferred_bad_unique (a b : H.ResidentObservation)
    (J J' : TimeSlabs) (w v : H.NeighborTransfer)
    (sw : a.transfer w) (sv : b.transfer v)
    (holdA : a.left.acquire≤a.slotEnd J) (holdB : b.left.acquire≤b.slotEnd J')
    (aboveA : a.slotEnd J<w.first.seen) (aboveB : b.slotEnd J'<v.first.seen)
    (edge : w.final=v.final) : a=b := by
  obtain ⟨⟨wc,wz,_,wa⟩,_⟩ := sw
  obtain ⟨⟨vc,vz,_,vb⟩,_⟩ := sv
  have sameC : w.first.donor=v.first.donor :=
    w.donor.symm.trans ((congrArg Receipt.donor edge).trans v.donor)
  have sameZ : w.first.target=v.first.target :=
    w.target.symm.trans ((congrArg Receipt.target edge).trans v.target)
  have ws : (H.atTime w.first.seen).Consecutive v.first.donor v.first.target := by
    simpa only [←sameC,←sameZ] using w.first.path
  have vs : (H.atTime v.first.seen).Consecutive w.first.donor w.first.target := by
    simpa only [sameC,sameZ] using v.first.path
  have sameRow : w.first.seen=v.first.seen := Nat.le_antisymm
    (Nat.le_of_not_gt (fun low=>w.first.earliest _ low vs))
    (Nat.le_of_not_gt (fun low=>v.first.earliest _ low ws))
  have nameC := wc.symm.trans (sameC.trans vc)
  have nameZ := wz.symm.trans (sameZ.trans vz)
  have root := (w.first.path.interior (H.ordered _ w.first.valid)).1
  have fixed := a.left.first_cut_donor_unique b.left nameC a.leftLive b.leftLive
    wa (sameRow ▸ vb) (by omega) (by omega) (wc ▸ root)
  exact a.keys_determine b fixed nameC nameZ

/-- The late donor branch always uses a center in the one fixed true-lag
subrun ending at the victim. Slabs from different thresholds may differ. -/
theorem late_center_in_lag (o : H.ResidentObservation) (J : TimeSlabs)
    (late : o.slotEnd J<o.left.acquire) :
    o.right.date<o.left.acquire ∧ o.left.acquire<o.right.acquire := by
  have clock := J.contains o.right.date
  exact ⟨Nat.lt_of_le_of_lt clock late,o.captures_ordered⟩

end ResidentObservation
end Trace
end DequeSplay
