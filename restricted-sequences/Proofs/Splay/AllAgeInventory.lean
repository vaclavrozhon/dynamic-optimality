import Splay.AllAgePhysicalBills
import Splay.ActualLag

/-! Finite universal inventories of the literal physical receipts and observations. -/
namespace DequeSplay.Trace
variable {H : Trace}

noncomputable instance observationFinite (H : Trace) : Fintype H.ResidentObservation :=
  Fintype.ofInjective (fun a : H.ResidentObservation => (a.left,a.right)) (by
    intro a b same
    obtain ⟨l,r⟩ := Prod.ext_iff.mp same
    exact ResidentObservation.extent l r (a.unique_row b l r))

noncomputable abbrev receiptPool (H : Trace) : Finset H.Receipt := Finset.univ
noncomputable abbrev observationPool (H : Trace) : Finset H.ResidentObservation := Finset.univ

@[simp] theorem mem_receiptPool (H : Trace) (e : H.Receipt) : e∈H.receiptPool := Finset.mem_univ _
@[simp] theorem mem_observationPool (H : Trace) (o : H.ResidentObservation) : o∈H.observationPool :=
  Finset.mem_univ _

/-- Each physical predecessor sends a distinct acquisition date to the genuine
lag rows already paid by the global first moment. -/
theorem macro_le_trueLag (J : TimeSlabs) (e : H.Receipt) :
    (macroPredecessors H.receiptPool J e).card≤e.trueLag := by
  classical
  apply Finset.card_le_card_of_injOn (f:=Receipt.acquire)
  · intro v hv
    obtain ⟨_,d,f,ac⟩ := Finset.mem_filter.mp hv
    exact e.lagRows_iff.mpr ⟨v.before.trans v.valid,(J.contains _).trans_lt f,ac,v.target,d ▸ v.pair⟩
  · intro a ha b hb time
    have same := (Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm
    apply a.same_pair b same
    rcases Nat.lt_trichotomy a.target b.target with lt|ident|gt
    · have := a.capture_order_same_donor b same lt; omega
    · exact ident
    · have := b.capture_order_same_donor a same.symm gt; omega

end DequeSplay.Trace
