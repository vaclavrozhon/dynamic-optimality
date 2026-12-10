import Splay.AllAgeGroup
import Splay.AllAgeCases
import Splay.AllAgeDispatch

/-! Multiplicities of actual resident observations over one donor and one date slab. -/
namespace DequeSplay.Trace
open SplayAllAge
open scoped Classical
variable {H : Trace}

/-- All earlier acquisitions by this donor strictly after the end of the target's slab. -/
def macroPredecessors (U : Finset H.Receipt) (J : TimeSlabs) (e : H.Receipt) : Finset H.Receipt :=
  U.filter (fun v => v.donor=e.donor ∧ J.upper (J.index e.date)<v.acquire ∧ v.acquire<e.acquire)

def receiptSlot (J : TimeSlabs) (e : H.Receipt) := (e.donor,J.index e.date)

/-- Among receipts acquired after the end of a common slot, only the last receipt
is absent from its own set of earlier acquisitions. -/
theorem post_cut_receipts (U E : Finset H.Receipt) (J : TimeSlabs) (site : Nat × Nat) (k : Nat)
    (included : E⊆U) (one : ∀e∈E, receiptSlot J e=site)
    (late : ∀e∈E,J.upper (J.index e.date)<e.acquire)
    (short : ∀e∈E,(macroPredecessors U J e).card<k) : E.card≤k := by
  classical
  rcases E.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨e,he,greatest⟩ := E.exists_max_image Receipt.target ne
  have sub : E.erase e ⊆ macroPredecessors U J e := by
    intro a ma
    obtain ⟨different,ha⟩ := Finset.mem_erase.mp ma
    have eq := (one a ha).trans (one e he).symm
    obtain ⟨donor,column⟩ := Prod.ext_iff.mp eq
    change a.donor=e.donor at donor
    change J.index a.date=J.index e.date at column
    have earlier : a.target<e.target := lt_of_le_of_ne (greatest a ha)
      (fun h => different (a.same_pair e donor h))
    exact Finset.mem_filter.mpr ⟨included ha,donor,column ▸ late a ha,
      a.capture_order_same_donor e donor earlier⟩
  have small := (Finset.card_le_card sub).trans_lt (short e he)
  have remove := Finset.card_erase_add_one he
  omega

namespace ResidentObservation

/-- For fixed old owner, slab and right receipt, each possible predecessor is
one of that receipt's actual earlier acquisitions after the cut. -/
theorem late_prior_count (U : Finset H.Receipt) (J : TimeSlabs) (E : Finset H.ResidentObservation)
    (e : H.Receipt) (leftMem : ∀o∈E,o.left∈U) (right : ∀o∈E,o.right=e)
    (late : ∀o∈E,J.upper (J.index o.right.date)<o.left.acquire) :
    E.card≤(macroPredecessors U J e).card := by
  classical
  apply Finset.card_le_card_of_injOn (f := ResidentObservation.left)
  · intro o mem
    have same := right o mem
    obtain rfl := same
    exact Finset.mem_filter.mpr ⟨leftMem _ mem,o.sameDonor,late _ mem,o.captures_ordered⟩
  · intro a ha b hb same
    exact extent same ((right a ha).trans (right b hb).symm)
      (a.unique_row b same ((right a ha).trans (right b hb).symm))

/-- At the old slot there are ≤k right receipts and, for each, ≤k possible
left predecessors; both follow from the measured lag rather than a degree assumption. -/
theorem late_slot_count (U : Finset H.Receipt) (J : TimeSlabs) (E : Finset H.ResidentObservation)
    (site : Nat × Nat) (k : Nat) (leftMem : ∀o∈E,o.left∈U) (rightMem : ∀o∈E,o.right∈U)
    (one : ∀o∈E,receiptSlot J o.right=site)
    (late : ∀o∈E,J.upper (J.index o.right.date)<o.left.acquire)
    (short : ∀o∈E,(macroPredecessors U J o.right).card<k) : E.card≤k*k := by
  classical
  let names := E.image ResidentObservation.right
  have per {P : H.Receipt → Prop} (test : ∀o∈E,P o.right) : ∀e∈names,P e := by
    intro e he
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp he
    exact test _ ho
  apply two_stage_fiber E ResidentObservation.right names k k
  · intro o ho; exact Finset.mem_image_of_mem _ ho
  · apply post_cut_receipts U names J site k (fun _ h=>per rightMem _ h) (per one)
      (per (fun o h => (late _ h).trans o.captures_ordered)) (per short)
  · intro e he
    exact (late_prior_count U J _ e (fun o h => leftMem _ (Finset.mem_filter.mp h).1)
      (fun o h => (Finset.mem_filter.mp h).2) (fun o h => late _ (Finset.mem_filter.mp h).1)).trans
      (Nat.le_of_lt (per (P := fun v => (macroPredecessors U J v).card<k) short e he))

/-- A durable recapture c→z identifies its old-cohort observation on the actual
acquisition row. All such recaptures lie after the common cut. -/
theorem paired_slot_count (U : Finset H.Receipt) (J : TimeSlabs) (E : Finset H.ResidentObservation)
    (site : Nat × Nat) (k : Nat) (pay : H.ResidentObservation → H.Receipt)
    (pool : ∀o∈E,pay o∈U) (one : ∀o∈E,receiptSlot J (pay o)=site)
    (valid : ∀o∈E,(pay o).donor=o.left.target ∧ (pay o).target=o.right.target ∧ (pay o).acquire=o.row)
    (late : ∀o∈E,J.upper (J.index (pay o).date)<(pay o).acquire)
    (short : ∀o∈E,(macroPredecessors U J (pay o)).card<k) : E.card≤k := by
  classical
  let R := E.image pay
  have per {P : H.Receipt → Prop} (test : ∀o∈E,P (pay o)) : ∀e∈R,P e := by
    intro e he
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp he
    exact test _ ho
  apply le_trans (b := R.card)
  · apply Finset.card_le_card_of_injOn (f:=pay) (fun o h=>Finset.mem_image_of_mem _ h)
    intro a ha b hb same
    obtain ⟨ac,az,atA⟩ := valid a ha
    obtain ⟨bc,bz,atB⟩ := valid b hb
    exact a.paired_recapture_unique b (pay a) (pay b) ac az atA bc bz atB
      (ac.symm.trans ((congrArg Receipt.donor same).trans bc))
      (az.symm.trans ((congrArg Receipt.target same).trans bz))
  · exact post_cut_receipts U R J site k (fun _ h=>per pool _ h) (per one) (per late) (per short)

/-- Early unpaired observations inject into their original center/slab sites. -/
def middleSlot (J : TimeSlabs) (o : H.ResidentObservation) := (o.left.target,J.index o.right.date)

theorem early_injective (J : TimeSlabs) (a b : H.ResidentObservation)
    (same : middleSlot J a=middleSlot J b)
    (aHeld : a.left.acquire≤a.slotEnd J) (aLive : a.slotEnd J≤a.left.donor)
    (bHeld : b.left.acquire≤b.slotEnd J) (bLive : b.slotEnd J≤b.left.donor)
    (ua : a.unpaired) (ub : b.unpaired) : a=b := by
  obtain ⟨name,col⟩ := Prod.ext_iff.mp same
  change J.index a.right.date=J.index b.right.date at col
  have endEq : a.slotEnd J=b.slotEnd J := congrArg J.upper col
  exact a.unpaired_cut_injective b name aHeld aLive (endEq ▸ bHeld) (endEq ▸ bLive) ua ub

theorem last_injective (J : TimeSlabs) (a b : H.ResidentObservation)
    (same : a.left.target=b.left.target)
    (aHeld : a.left.acquire≤a.slotEnd J) (aLive : a.slotEnd J≤a.left.donor)
    (bHeld : b.left.acquire≤b.slotEnd J) (bLive : b.slotEnd J≤b.left.donor)
    (ua : a.unpaired) (ub : b.unpaired)
    (aa bb : H.NeighborOrigin) (ha : a.origin aa) (hb : b.origin bb)
    (la : aa.Last) (lb : bb.Last) : a=b := by
  have d := (aa.last_unique_tag bb la lb (ha.1.trans (same.trans hb.1.symm))).2
  have sameDate := ha.2.2.1.symm.trans (d.trans hb.2.2.1)
  exact early_injective J a b (Prod.ext same (congrArg J.index sameDate))
    aHeld aLive bHeld bLive ua ub

/-- At most two starting columns reach one terminal column. An early unpaired
observation at each starting column is unique at the cut. -/
theorem transferred_slot_count (J : TimeSlabs) (E : Finset H.ResidentObservation) (site : Nat × Nat)
    (held : ∀o∈E,o.left.acquire≤o.slotEnd J) (alive : ∀o∈E,o.slotEnd J≤o.left.donor)
    (unpaired : ∀o∈E,o.unpaired)
    (pay : ∀o∈E,∃w : H.NeighborTransfer,o.transfer w ∧ receiptSlot J w.final=site) : E.card≤2 := by
  classical
  let col (o : H.ResidentObservation) := J.index o.right.date
  let cols := E.image col
  have owner (o : H.ResidentObservation) (m : o∈E) : o.left.target=site.1 := by
    obtain ⟨w,proper,eq⟩ := pay o m
    exact proper.1.1.symm.trans (w.donor.symm.trans (congrArg Prod.fst eq))
  have inj : Set.InjOn col (↑E : Set H.ResidentObservation) := by
    intro a ha b hb eq
    exact early_injective J a b (Prod.ext ((owner a ha).trans (owner b hb).symm) eq)
      (held a ha) (alive a ha) (held b hb) (alive b hb) (unpaired a ha) (unpaired b hb)
  have visible := NeighborTransfer.last_column_bound (H:=H) J site.1 site.2 cols.toList cols.nodup_toList (by
    intro i hi
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hi)
    obtain ⟨w,proper,ends⟩ := pay o ho
    exact ⟨w,proper.1.1.trans (owner o ho),congrArg Prod.snd ends,congrArg J.index proper.1.2.2.1⟩)
  simpa [cols,Finset.card_image_of_injOn inj] using visible

end ResidentObservation
end DequeSplay.Trace
