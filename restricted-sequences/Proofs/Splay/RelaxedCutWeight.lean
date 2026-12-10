import Splay.RelaxedEncounterSites
import Splay.AllAgePhysicalBills
import Splay.ReceiptCuts

namespace DequeSplay.Relaxed.Trace
variable {κ : Nat} {H : Trace κ}

theorem Receipt.equal_of_acquire (a b : H.Receipt) (same : a.donor=b.donor)
    (eq : a.acquire=b.acquire) : a=b := by
  apply a.same_pair b same
  rcases Nat.lt_trichotomy a.target b.target with lt|eq|gt
  · have := a.capture_order_same_donor b same lt;omega
  · exact eq
  · have := b.capture_order_same_donor a same.symm gt;omega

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


theorem Encounter.at_receipt_lag (e : H.Receipt) (J : TimeSlabs) :
    (ofReceipt e).macroLag J ≤ e.trueLag := macro_le_trueLag J e

namespace ReceiptSites
def sites (E : Finset H.Receipt) (J : TimeSlabs) := E.image (receiptSlot J)
end ReceiptSites
namespace ReceiptCutWeight
theorem far_same (a b : H.Receipt) (same : a.date=b.date) : a.target=b.target := by
  have aa:=a.far
  have bb:=b.far
  rw [same] at aa
  rcases aa with l|l <;> rcases bb with r|r <;> rw [l] at r <;> simpa using r
end ReceiptCutWeight
namespace ReceiptCutWeight
open Finset
noncomputable section
open Classical



/-- Receipts already captured by the slab end have pairwise distinct dates:
two edges into the same target cannot straddle the same cut. -/
theorem stored (E : Finset H.Receipt) (J : TimeSlabs) (D : Finset Nat)
    (targets : ∀e∈E,e.target∈D)
    (atCut : ∀e∈E,e.acquire≤J.upper (J.index e.date) ∧ J.upper (J.index e.date)<e.donor) :
    E.card ≤ ∑z∈D,(H.farTimes z).length := by
  let F := D.biUnion (fun z=>(H.farTimes z).toFinset)
  have inj : E.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn Receipt.date
    · intro e mem
      have dates := e.tagOnCapture.1
      have before := e.before
      have valid := e.valid
      exact Finset.mem_biUnion.mpr ⟨_,targets e mem,
        List.mem_toFinset.mpr (mem_farTimes.mpr ⟨by omega,e.far⟩)⟩
    · intro e me f mf same
      have name := far_same e f same
      have early := atCut e me
      have later := atCut f mf
      rw [same] at early
      apply e.same_pair f _ name
      rcases Nat.lt_trichotomy e.donor f.donor with lt|eq|gt
      · have disjoint := e.next_acquisition f name lt
        omega
      · exact eq
      · have disjoint := f.next_acquisition e name.symm gt
        omega
  exact inj.trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun z _=>List.toFinset_card_le (H.farTimes z))))

theorem after_end (U E : Finset H.Receipt) (J : TimeSlabs) (k : Nat)
    (late : ∀e∈E,J.upper (J.index e.date)<e.acquire)
    (included : E⊆U) (short : ∀e∈E,(macroPredecessors U J e).card<k) :
    E.card ≤ (ReceiptSites.sites E J).card*k := by
  let S := ReceiptSites.sites E J
  apply SplayAllAge.FiberReceipt.card_bound (S := Nat×Nat)
  refine ⟨S,receiptSlot J,?_,Nat.le_refl _,?_⟩
  · intro e mem; exact mem_image_of_mem _ mem
  · intro q mq
    let G := E.filter (fun e => receiptSlot J e=q)
    exact post_cut_receipts U G J q k (fun _ h=>included (mem_filter.mp h).1)
      (fun _ h=>(mem_filter.mp h).2) (fun e h=>late e (mem_filter.mp h).1)
      (fun e h=>short e (mem_filter.mp h).1)

/-- Selected deaths are the only cuts. Each early occurrence costs one of the
target's promotions, and after-end multiplicity is at most k per occupied cell. -/
theorem target_weight (E : Finset H.Receipt) (A D : Finset Nat) (k : Nat)
    (targets : ∀e∈E,e.target∈D) (donors : ∀e∈E,e.donor∈A)
    (short : ∀e∈E,e.trueLag<k) :
    E.card ≤ (∑z∈D,(H.farTimes z).length) +
      (ReceiptSites.sites E (TimeSlabs.ofCuts A.toList H.n)).card*k := by
  let J := TimeSlabs.ofCuts A.toList H.n
  let P := fun e : H.Receipt => e.acquire≤J.upper (J.index e.date)
  let old := E.filter P
  let rest := E.filter (fun e=>¬P e)
  have ends (e : H.Receipt) (m : e∈E) : J.upper (J.index e.date)<e.donor := by
    exact TimeSlabs.before_upper_cut A.toList H.n (Finset.mem_toList.mpr (donors e m))
      (e.tagOnCapture.1.trans e.before)
  have first := stored old J D (fun e m=>targets e (mem_filter.mp m).1)
    (fun e m=>⟨(mem_filter.mp m).2,ends e (mem_filter.mp m).1⟩)
  have other := after_end H.receiptPool rest J k (fun _ h=>Nat.lt_of_not_ge (mem_filter.mp h).2)
    (fun _ _=>Finset.mem_univ _) (fun e h=>(macro_le_trueLag J e).trans_lt (short e (mem_filter.mp h).1))
  have sub : ReceiptSites.sites rest J ⊆ ReceiptSites.sites E J :=
    Finset.image_subset_image (Finset.filter_subset ..)
  have partition : old.card+rest.card=E.card := Finset.card_filter_add_card_filter_not (s:=E) P
  rw [←partition]
  exact Nat.add_le_add first (other.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub)))

end
end ReceiptCutWeight
end DequeSplay.Relaxed.Trace
