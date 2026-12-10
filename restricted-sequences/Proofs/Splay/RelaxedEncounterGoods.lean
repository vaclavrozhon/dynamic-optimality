import Splay.RelaxedPreviousRounds
import Splay.RelaxedCohortAge
import Splay.RelaxedCutWeight

/-! Two physical cases suffice in a fixed height group. At a stored-resident
site the cut determines the original donor. The observed active round then
determines the observation. -/
namespace DequeSplay.Relaxed.Trace
open DequeHorizontal SplayAllAge
variable {κ : Nat} {H : Trace κ}

def encounterGoodCoefficient := 6*(5*chunkCoefficient+1)

namespace Encounter
theorem at_observation_age (o : H.ResidentObservation) (J : TimeSlabs)
    (held : o.left.acquire≤J.upper (J.index o.right.date)) :
    (ofObservation o).macroLag J≤Cohort.productiveAge o :=
  Cohort.stored_receipts_le_previous o H.receiptPool _ held
end Encounter

namespace ResidentObservation
def slotEnd (o : H.ResidentObservation) (J : TimeSlabs) := J.upper (J.index o.right.date)
def middleSlot (J : TimeSlabs) (o : H.ResidentObservation) := (o.left.target,J.index o.right.date)

theorem stored_slot_count (E : Finset H.ResidentObservation) (J : TimeSlabs)
    (site : Nat×Nat) (k : Nat) (one : ∀o∈E,middleSlot J o=site)
    (held : ∀o∈E,o.left.acquire≤o.slotEnd J) (live : ∀o∈E,o.slotEnd J≤o.left.donor)
    (productive : E⊆Cohort.productiveObs H) (young : ∀o∈E,Cohort.productiveAge o<k) : E.card≤k := by
  classical
  rw [←Finset.card_range k]
  apply Finset.card_le_card_of_injOn (f:=Cohort.productiveAge)
  · intro o ho; exact Finset.mem_range.mpr (young o ho)
  · intro a ha b hb eq
    obtain ⟨name,col⟩:=Prod.ext_iff.mp ((one a ha).trans (one b hb).symm)
    change J.index a.right.date=J.index b.right.date at col
    have sameCut : a.slotEnd J=b.slotEnd J := congrArg J.upper col
    have owner := a.left.donor_at_cut b.left name (held a ha) (live a ha)
      (sameCut ▸ held b hb) (sameCut ▸ live b hb)
    exact a.root_and_row_unique b name (Cohort.age_row_unique a b (productive ha) (productive hb) owner eq)

/-- Fixing the right receipt and a productive age fixes the row, hence also
the literal preceding resident. This holds even when both survive this row. -/
theorem late_slot_age (J : TimeSlabs) (E : Finset H.ResidentObservation) (site : Nat×Nat)
    (k : Nat) (one : ∀o∈E,receiptSlot J o.right=site)
    (late : ∀o∈E,o.slotEnd J<o.left.acquire)
    (short : ∀o∈E,(macroPredecessors H.receiptPool J o.right).card<k)
    (prod : E⊆Cohort.productiveObs H) (young : ∀o∈E,Cohort.productiveAge o<k) :
    E.card≤k*k := by
  classical
  let rs:=E.image ResidentObservation.right
  have per {P : H.Receipt→Prop} (all : ∀o∈E,P o.right) : ∀r∈rs,P r := by
    intro r m; obtain ⟨o,mo,rfl⟩:=Finset.mem_image.mp m; exact all o mo
  apply two_stage_fiber E ResidentObservation.right rs k k (fun o m=>Finset.mem_image_of_mem _ m)
  · apply post_cut_receipts H.receiptPool rs J site k (by simp) (per one)
      (per (fun o m=>(late o m).trans o.captures_ordered)) (per short)
  · intro r _
    rw [←Finset.card_range k]
    apply Finset.card_le_card_of_injOn (f:=Cohort.productiveAge)
    · intro o m; exact Finset.mem_range.mpr (young o (Finset.mem_filter.mp m).1)
    · intro a ma b mb age
      obtain ⟨ha,ar⟩:=Finset.mem_filter.mp ma
      obtain ⟨hb,br⟩:=Finset.mem_filter.mp mb
      have right:=ar.trans br.symm
      have own:=a.sameDonor.trans ((congrArg Receipt.donor right).trans b.sameDonor.symm)
      exact a.right_and_row_unique b right (Cohort.age_row_unique a b (prod ha) (prod hb) own age)

/-- Both types of mark use precisely the same literal encounter calendar.
The late fiber uses the right receipt and its earlier left receipt. The
stored fiber uses only the rank of the physical round of the old release. -/
theorem encounter_good_bound (G : Finset H.ResidentObservation) (A : Finset Nat) (k K : Nat)
    (_pk : 0<k) (pK : 0<K) (prod : G⊆Cohort.productiveObs H)
    (lag : ∀o∈G,o.right.trueLag<k) (age : ∀o∈G,Cohort.productiveAge o<k)
    (oldHigh : ∀o∈G,o.right.donor∈A) (centerHigh : ∀o∈G,o.left.target∈A)
    (low : ∀o∈G,(H.farTimes o.right.target).length≤K) :
    G.card ≤ encounterGoodCoefficient*(k+1)^3*K*A.card := by
  classical
  rcases G.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨w,hw⟩:=ne
  have apos : 0<A.card := Finset.card_pos.mpr ⟨_,oldHigh w hw⟩
  let J := TimeSlabs.ofCuts A.toList H.n
  let price := (k+1)*((5*chunkCoefficient)*((K+2)*max A.card (A.card+1))+A.card)
  have columns (o : H.ResidentObservation) : J.index o.right.date<A.card+1 := by
    have valid := o.right.tagOnCapture.1.trans (o.right.before.trans o.right.valid)
    simpa [J] using Nat.lt_succ_of_le (TimeSlabs.within A.toList H.n valid.le)
  have live (o : H.ResidentObservation) (g : o∈G) : o.slotEnd J≤o.left.donor := by
    have lo := o.right.tagOnCapture.1.trans o.right.before
    exact (TimeSlabs.before_upper_cut A.toList H.n (Finset.mem_toList.mpr (oldHigh o g)) lo).le.trans
      (le_of_eq o.sameDonor.symm)
  let L := G.filter (fun o=>o.slotEnd J<o.left.acquire)
  let S := G.filter (fun o=>o.left.acquire≤o.slotEnd J)
  have lateS (o) (m : o∈L) : o∈G ∧ o.slotEnd J<o.left.acquire := Finset.mem_filter.mp m
  have heldS (o) (m : o∈S) : o∈G ∧ o.left.acquire≤o.slotEnd J := Finset.mem_filter.mp m
  have lBill : L.card≤price*(k*k) := by
    let slot (o : H.ResidentObservation) := receiptSlot J o.right
    apply two_stage_fiber L slot (L.image slot) price (k*k) (fun o m=>Finset.mem_image_of_mem _ m)
    · exact Encounter.sites_budget L (fun o=>Encounter.ofReceipt o.right) J A (A.card+1) k K
        (fun o m=>(Encounter.at_receipt_lag o.right J).trans_lt (lag o (lateS o m).1))
        (fun o m=>low o (lateS o m).1) (fun o m=>oldHigh o (lateS o m).1) (fun o _=>columns o)
    · intro i _
      let F := L.filter (fun o=>slot o=i)
      have one (o) (m : o∈F) : receiptSlot J o.right=i := (Finset.mem_filter.mp m).2
      have late (o) (m : o∈F) : o.slotEnd J<o.left.acquire := (lateS o (Finset.mem_filter.mp m).1).2
      have short (o) (m : o∈F) : (macroPredecessors H.receiptPool J o.right).card<k :=
        (H.macro_le_trueLag J o.right).trans_lt (lag o (lateS o (Finset.mem_filter.mp m).1).1)
      exact late_slot_age J F i k one late short
        (fun _ m=>prod (lateS _ (Finset.mem_filter.mp m).1).1)
        (fun o m=>age o (lateS o (Finset.mem_filter.mp m).1).1)
  have sBill : S.card≤price*k := by
    let slot := middleSlot (H:=H) J
    apply two_stage_fiber S slot (S.image slot) price k (fun o m=>Finset.mem_image_of_mem _ m)
    · exact Encounter.sites_budget S Encounter.ofObservation J A (A.card+1) k K
        (fun o m=>(Encounter.at_observation_age o J (heldS o m).2).trans_lt (age o (heldS o m).1))
        (fun o m=>low o (heldS o m).1) (fun o m=>centerHigh o (heldS o m).1) (fun o _=>columns o)
    · intro i _
      apply stored_slot_count _ J i k (fun _ m=>(Finset.mem_filter.mp m).2)
        (fun o m=>(heldS o (Finset.mem_filter.mp m).1).2)
        (fun o m=>live o (heldS o (Finset.mem_filter.mp m).1).1)
        (fun _ m=>prod (heldS _ (Finset.mem_filter.mp m).1).1)
        (fun o m=>age o (heldS o (Finset.mem_filter.mp m).1).1)
  have cover : G⊆L∪S := by
    intro o m; apply Finset.mem_union.mpr
    rcases Nat.lt_or_ge (o.slotEnd J) o.left.acquire with l|s
    · exact .inl (Finset.mem_filter.mpr ⟨m,l⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨m,s⟩)
  have factor : (K+2)*max A.card (A.card+1)≤(3*K)*(2*A.card) := by
    rw [Nat.max_eq_right (Nat.le_succ _)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have unit : A.card≤K*A.card := by simpa using Nat.mul_le_mul_right A.card pK
  have cap : price≤(k+1)*(encounterGoodCoefficient*K*A.card) := by
    apply Nat.mul_le_mul_left
    dsimp only [encounterGoodCoefficient]
    nlinarith only [Nat.mul_le_mul_left (5*chunkCoefficient) factor,unit,Nat.zero_le (K*A.card)]
  calc
    G.card ≤ L.card+S.card := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    _ ≤ price*(k*k+k) := by rw [Nat.mul_add]; exact Nat.add_le_add lBill sBill
    _ ≤ ((k+1)*(encounterGoodCoefficient*K*A.card))*((k+1)^2) :=
      Nat.mul_le_mul cap (by nlinarith only [Nat.zero_le k])
    _ = _ := by ring

end ResidentObservation
end DequeSplay.Relaxed.Trace
