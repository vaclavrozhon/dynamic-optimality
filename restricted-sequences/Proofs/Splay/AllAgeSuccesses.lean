import Splay.AllAgeInventory

/-! All five good branches on one actual high-row calendar. -/
namespace DequeSplay.Trace
open SplayAllAge
open scoped Classical
variable {H : Trace}

/-- Only support of actual donor/slab cells is priced by the matrix lemmas.
Every multiplicity on the observation side is proved separately in PhysicalBills. -/
structure GoodWindows (H : Trace) (J : TimeSlabs) (A : Finset Nat) (k K B C : Nat) : Prop where
  receipt : ∀E : Finset H.Receipt,
    (∀e∈E,e.donor∈A) → (∀e∈E,(H.farTimes e.target).length≤K) →
    (∀e∈E,(macroPredecessors E J e).card<k) →
    (E.image (receiptSlot J)).card≤C*(k+1)*B*A.card
  changed : ∀S : Finset (Nat × Nat), (∀i∈S,∃m : H.NeighborMark,
    (m.donor,J.index m.date)=i ∧ m.donor∈A ∧ (H.farTimes m.target).length≤K) →
    S.card≤C*B*A.card

private noncomputable def imageBill {X Y : Type*} [DecidableEq Y] {S : Finset X}
    (code : X→Y) {b m : Nat} (occ : (S.image code).card≤b)
    (fiber : ∀i,(S.filter (fun x=>code x=i)).card ≤ m) : FiberReceipt S Y b m :=
  ⟨S.image code,code,(fun _ h=>Finset.mem_image_of_mem _ h),occ,(fun i _=>fiber i)⟩

private theorem single_site {X S : Type*} [DecidableEq S] (U : Finset X) (code : X→S)
    (separate : Set.InjOn code (↑U : Set X)) (i : S) : (U.filter (fun x=>code x=i)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ma,ca⟩ := Finset.mem_filter.mp ha
  obtain ⟨mb,cb⟩ := Finset.mem_filter.mp hb
  exact separate ma mb (ca.trans cb.symm)

private theorem occupied_receipts {X : Type*} {J : TimeSlabs} {A : Finset Nat} {k K B C : Nat}
    (W : GoodWindows H J A k K B C) (S : Finset X) (pay : X→H.Receipt)
    (high : ∀o∈S,(pay o).donor∈A) (cap : ∀o∈S,(H.farTimes (pay o).target).length≤K)
    (short : ∀o∈S,(macroPredecessors H.receiptPool J (pay o)).card<k) :
    (S.image (fun o=>receiptSlot J (pay o))).card≤C*(k+1)*B*A.card := by
  classical
  let E := S.image pay
  have liftP {P : H.Receipt → Prop} (h : ∀o∈S,P (pay o)) : ∀e∈E,P e := by
    intro e he; obtain ⟨o,m,rfl⟩ := Finset.mem_image.mp he; exact h _ m
  have root := W.receipt E (liftP high) (liftP cap) (by
    intro e he
    have capE := liftP (P:=fun v => (macroPredecessors H.receiptPool J v).card<k) short e he
    apply Nat.lt_of_le_of_lt _ capE
    apply Finset.card_le_card
    intro f hf; exact Finset.mem_filter.mpr ⟨H.mem_receiptPool f,(Finset.mem_filter.mp hf).2⟩)
  simpa [E,Finset.image_image,Function.comp_def] using root

namespace ResidentObservation

def lateBranch (J : TimeSlabs) (short : H.Receipt→Prop) (o : H.ResidentObservation) :=
  o.slotEnd J<o.left.acquire ∧ short o.right

def pairedBranch (J : TimeSlabs) (short : H.Receipt→Prop) (o : H.ResidentObservation) :=
  o.left.acquire≤o.slotEnd J ∧ ∃e, o.pairedReceipt e ∧ short e

def changedBranch (J : TimeSlabs) (o : H.ResidentObservation) :=
  o.left.acquire≤o.slotEnd J ∧ o.unpaired ∧ ∃m,o.changedMark m

def lastBranch (J : TimeSlabs) (o : H.ResidentObservation) :=
  o.left.acquire≤o.slotEnd J ∧ o.unpaired ∧ ∃a,o.origin a ∧ a.Last

def transferredBranch (J : TimeSlabs) (short : H.Receipt→Prop) (o : H.ResidentObservation) :=
  o.left.acquire≤o.slotEnd J ∧ o.unpaired ∧ ∃w,o.transfer w ∧ (slabFree J w.final ∨ short w.final)

private theorem zero_or_short {J : TimeSlabs} {k : Nat} (pos : 0<k) (short : H.Receipt→Prop)
    (valid : ∀e,short e → (macroPredecessors H.receiptPool J e).card<k) (e : H.Receipt)
    (h : slabFree J e ∨ short e) : (macroPredecessors H.receiptPool J e).card<k := by
  rcases h with free|ok
  · have empty : macroPredecessors H.receiptPool J e=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      obtain ⟨_,same,lo,hi⟩ := Finset.mem_filter.mp hv
      exact free v same lo hi)
    simpa [empty] using pos
  · exact valid _ ok

/-- The set `G` may be any selection of good true observations in the specified
height class. The proof uses only genuine selected tags, releases, and recaptures. -/
noncomputable def actual_group (G : Finset H.ResidentObservation) (J : TimeSlabs) (A : Finset Nat)
    (k K B C : Nat) (pos : 0<k) (short : H.Receipt→Prop)
    (sound : ∀e,short e→(macroPredecessors H.receiptPool J e).card<k)
    (W : GoodWindows H J A k K B C) (goods : ∀o∈G,o.Good J short)
    (oldHigh : ∀o∈G,o.right.donor∈A) (centerHigh : ∀o∈G,o.left.target∈A)
    (low : ∀o∈G,(H.farTimes o.right.target).length≤K)
    (live : ∀o∈G,o.slotEnd J≤o.left.donor) : AllAgeGroup G (Nat×Nat) Nat C k B A.card := by
  classical
  let L := G.filter (lateBranch J short)
  let P := G.filter (pairedBranch J short)
  let M := G.filter (changedBranch J)
  let Z := G.filter (lastBranch J)
  let F := G.filter (transferredBranch J short)
  have specL (o) (h : o∈L) : o∈G ∧ lateBranch J short o := Finset.mem_filter.mp h
  have specP (o) (h : o∈P) : o∈G ∧ pairedBranch J short o := Finset.mem_filter.mp h
  have specM (o) (h : o∈M) : o∈G ∧ changedBranch J o := Finset.mem_filter.mp h
  have specZ (o) (h : o∈Z) : o∈G ∧ lastBranch J o := Finset.mem_filter.mp h
  have specF (o) (h : o∈F) : o∈G ∧ transferredBranch J short o := Finset.mem_filter.mp h
  refine ⟨L,P,M,Z,F,?_,?_,?_,?_,?_,?_⟩
  · intro o ho
    simp only [L,P,M,Z,F,Finset.mem_union,Finset.mem_filter]
    cases goods o ho with
    | late a b => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ho,a,b⟩)))
    | paired a e b c => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ho,a,e,b,c⟩)))
    | changed a b m c => exact Or.inl (Or.inl (Or.inr ⟨ho,a,b,m,c⟩))
    | last a b e c d => exact Or.inl (Or.inr ⟨ho,a,b,e,c,d⟩)
    | transferred a b w c d => exact Or.inr ⟨ho,a,b,w,c,d⟩
  · apply imageBill (fun o=>receiptSlot J o.right)
    · exact occupied_receipts W L ResidentObservation.right (fun o h=>oldHigh _ (specL o h).1)
        (fun o h=>low _ (specL o h).1) (fun o h=>sound _ (specL o h).2.2)
    · intro i
      apply le_trans (late_slot_count H.receiptPool J _ i k (fun _ _=>H.mem_receiptPool _)
        (fun _ _=>H.mem_receiptPool _) (fun _ h=>(Finset.mem_filter.mp h).2)
        (fun o h=>(specL o (Finset.mem_filter.mp h).1).2.1)
        (fun o h=>sound _ (specL o (Finset.mem_filter.mp h).1).2.2))
      nlinarith
  · let pay (o : H.ResidentObservation) := if m:o∈P then Classical.choose (specP o m).2.2 else o.right
    have receipt (o) (m : o∈P) : o.pairedReceipt (pay o) ∧ short (pay o) := by
      simpa [pay,m] using Classical.choose_spec (specP o m).2.2
    apply imageBill (fun o=>receiptSlot J (pay o))
    · exact occupied_receipts W P pay (fun o m => (receipt o m).1.1 ▸ centerHigh _ (specP o m).1)
        (fun o m => (receipt o m).1.2.1 ▸ low _ (specP o m).1)
        (fun o m => sound _ (receipt o m).2)
    · intro i
      apply le_trans (paired_slot_count H.receiptPool J _ i k pay (fun _ _=>H.mem_receiptPool _)
        (fun _ h=>(Finset.mem_filter.mp h).2) (fun o h=>by
          obtain ⟨c,z,t,_⟩ := (receipt o (Finset.mem_filter.mp h).1).1; exact ⟨c,z,t⟩)
        (fun o h=>by
          have m := (Finset.mem_filter.mp h).1
          obtain ⟨_,_,t,d⟩ := (receipt o m).1
          rw [d,t]
          exact (live o (specP o m).1).trans_lt o.leftLive.1)
        (fun o h=>sound _ (receipt o (Finset.mem_filter.mp h).1).2))
      omega
  · apply imageBill (middleSlot J)
    · apply W.changed
      intro i h
      obtain ⟨o,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨e,ed,ez,ef⟩ := (specM o m).2.2.2
      exact ⟨e,Prod.ext ed (congrArg J.index ef),ed ▸ centerHigh o (specM o m).1,ez ▸ low o (specM o m).1⟩
    · intro i
      apply le_trans (single_site M (middleSlot J) (fun a ha b hb eq=>
        early_injective J a b eq (specM a ha).2.1 (live _ (specM a ha).1)
          (specM b hb).2.1 (live _ (specM b hb).1) (specM a ha).2.2.1 (specM b hb).2.2.1) i)
      decide
  · apply imageBill (fun o=>o.left.target)
    · apply Finset.card_le_card
      intro x hx; obtain ⟨o,h,rfl⟩ := Finset.mem_image.mp hx; exact centerHigh _ (specZ _ h).1
    · intro i
      apply le_trans (single_site Z (fun o=>o.left.target) (fun a ha b hb eq=>by
        obtain ⟨aa,ma,la⟩ := (specZ a ha).2.2.2
        obtain ⟨bb,mb,lb⟩ := (specZ b hb).2.2.2
        exact last_injective J a b eq (specZ a ha).2.1 (live _ (specZ a ha).1)
          (specZ b hb).2.1 (live _ (specZ b hb).1) (specZ a ha).2.2.1 (specZ b hb).2.2.1 aa bb ma mb la lb) i)
      decide
  · let pay (o : H.ResidentObservation) := if m:o∈F then (Classical.choose (specF o m).2.2.2).final else o.right
    have receipt (o) (m : o∈F) : ∃w : H.NeighborTransfer,o.transfer w ∧ w.final=pay o ∧
        (slabFree J w.final ∨ short w.final) := by
      let w := Classical.choose (specF o m).2.2.2
      have s := Classical.choose_spec (specF o m).2.2.2
      exact ⟨w,s.1,by simp [w,pay,m],s.2⟩
    apply imageBill (fun o=>receiptSlot J (pay o))
    · apply occupied_receipts W F pay
      · intro o m; obtain ⟨w,h,done,_⟩ := receipt o m; rw [←done]
        exact (w.donor.trans h.1.1) ▸ centerHigh o (specF o m).1
      · intro o m; obtain ⟨w,h,done,_⟩ := receipt o m; rw [←done]
        exact (w.target.trans h.1.2.1) ▸ low o (specF o m).1
      · intro o m; obtain ⟨w,h,eq,ok⟩ := receipt o m
        exact eq ▸ zero_or_short pos short sound _ ok
    · intro i
      apply le_trans (transferred_slot_count J _ i (fun o h=>(specF o (Finset.mem_filter.mp h).1).2.1)
        (fun o h=>live o (specF o (Finset.mem_filter.mp h).1).1)
        (fun o h=>(specF o (Finset.mem_filter.mp h).1).2.2.1) (fun o h=>by
          obtain ⟨m,atSite⟩ := Finset.mem_filter.mp h
          obtain ⟨w,ok,eq,_⟩ := receipt o m
          exact ⟨w,ok,(congrArg (receiptSlot J) eq).trans atSite⟩))
      decide

end ResidentObservation
end DequeSplay.Trace
