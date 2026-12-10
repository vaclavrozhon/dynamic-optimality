import SplayLaminar.PacketPendingHull
import SplayLaminar.PacketSpanMatching

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {u v : Tree}
def unmatched (r : SweepRow hi l l' u v) : Finset Nat := match r with
  | .own _ _ _ m .. => singleNames m
  | _ => ∅

theorem interval_coverage (r : SweepRow hi l l' u v) (lo high : Nat)
    (paired : ∀y∈r.unmatched,lo≤y → y≤high → False) :
    (r.roots.filter (fun x=>lo≤x ∧ x≤high)).card ≤
    2*(r.roots.filter (fun x=>lo≤x ∧ x≤high ∧ r.Loses x)).card+2 := by
  cases r with
  | idle | far => simp [roots]
  | own x T m bst has lx hx src shape tape =>
    have ord := clip_order x hi T bst
    rw [←shape] at ord
    exact span_matching m ord lo high paired
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

/-- The actual extremal candidates at a date when one packet has a first
cross. Their membership and ranks are recoverable from Y and its dates. -/
structure Bill (Y : Finset Nat) (date : Nat → Fin n) (i : Fin n) where
  x : Nat
  mark : x ∈ Y
  now : date x = i
  lower : Nat
  upper : Nat
  lmem : lower ∈ Y
  umem : upper ∈ Y
  ldate : i ≤ date lower
  udate : i ≤ date upper
  between : ∀y∈Y, i ≤ date y → lower ≤ y ∧ y ≤ upper

def billAt (Y : Finset Nat) (date : Nat → Fin n) {i : Fin n} (exists_ : ∃y∈Y,date y=i) :
    Bill Y date i := by
  let now := Classical.choose exists_
  have witness := Classical.choose_spec exists_
  let waiting := Y.filter (fun y=>i≤date y)
  have filled : waiting.Nonempty := ⟨now,mem_filter.2 ⟨witness.1,witness.2.ge⟩⟩
  have l := mem_filter.1 (min'_mem waiting filled)
  have u := mem_filter.1 (max'_mem waiting filled)
  refine ⟨now,witness.1,witness.2,_,_,l.1,u.1,l.2,u.2,?_⟩
  intro y ym tm
  exact ⟨min'_le waiting y (mem_filter.2 ⟨ym,tm⟩),le_max' waiting y (mem_filter.2 ⟨ym,tm⟩)⟩

def Bill.ground {Y : Finset Nat} {date : Nat → Fin n} {i : Fin n} (B : Bill Y date i) :
    Finset Nat := (H.step i).roots.filter (fun y=>B.lower≤y ∧ y≤B.upper)

def Bill.clean {Y : Finset Nat} {date : Nat → Fin n} {i : Fin n} (B : Bill Y date i) : Prop :=
  ∀y∈(H.step i).unmatched,B.lower≤y → y≤B.upper → False

/-- Between successive billed dates the entire native root population
strictly decreases, and on clean dates at sizes at least four it falls
by at least one quarter, even if many dates intervene. -/
theorem native_span_step {Y : Finset Nat} {date : Nat→Fin n} {f : Nat→Nat}
    (mono : Monotone f) (one : H.Singles f) (first : ∀y∈Y,H.First f y (date y))
    (same : ∀x∈Y,∀y∈Y,origin (H.state 0) f x=origin (H.state 0) f y)
    (quiet : ∀a∈Y,∀b∈Y,∀y,a≤y → y≤b → ∀i,y∉(H.step i).resetsAt f)
    (noSource : ∀a∈Y,∀b∈Y,∀y,a≤y → y≤b → ∀i,(H.step i).source≠some y)
    {s t : Fin n} (st : s<t) (old : Bill Y date s) (new_ : Bill Y date t) :
    (new_.ground H).card < (old.ground H).card ∧
    (old.clean H → 4 ≤ (old.ground H).card →
      4*(new_.ground H).card ≤ 3*(old.ground H).card) := by
  have paid : H.First f old.x s := Eq.mp (congrArg (H.First f old.x) old.now) (first _ old.mark)
  have boundL := old.between _ new_.lmem (st.le.trans new_.ldate)
  have boundH := old.between _ new_.umem (st.le.trans new_.udate)
  have before {y} (mem:y∈new_.ground H) :
      y∈old.ground H ∧ ¬ (H.step s).Loses y := by
    obtain ⟨seen,ay,yb⟩ := mem_filter.1 mem
    have quiet_ := quiet _ new_.lmem _ new_.umem y ay yb
    have source_ := noSource _ new_.lmem _ new_.umem y ay yb t
    have mid := same _ new_.lmem _ new_.umem
    have left := first _ new_.lmem
    have right := first _ new_.umem
    have earlier := H.span_root_before mono one left right paid (same _ old.mark _ new_.lmem)
      mid ay yb st.le new_.ldate new_.udate quiet_ source_ seen
    exact ⟨mem_filter.2 ⟨earlier,boundL.1.trans ay,yb.trans boundH.2⟩,
      H.span_root_did_not_lose mono one left right mid ay yb st new_.ldate new_.udate quiet_ source_ seen⟩
  have oldHit : old.x∈old.ground H := by
    have ready := ((H.step s).cross_neighbor (H.ordered _) f paid.hit).choose_spec.1.1
    exact mem_filter.2 ⟨ready,old.between _ old.mark old.now.ge⟩
  have gone : old.x∉new_.ground H := by
    intro m
    obtain ⟨_,lx,xh⟩ := mem_filter.1 m
    exact H.span_no_cross mono one (first _ new_.lmem) (first _ new_.umem)
      (same _ new_.lmem _ new_.umem) lx xh (st.trans_le new_.ldate) (st.trans_le new_.udate)
      (quiet _ new_.lmem _ new_.umem _ lx xh) paid.hit
  have sub : new_.ground H ⊆ old.ground H := fun _ m=>(before m).1
  have strict := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub,fun eq=>gone (eq ▸ oldHit)⟩)
  refine ⟨strict,?_⟩
  intro clean size
  let lose := (H.step s).roots.filter (fun y=>old.lower≤y ∧ y≤old.upper ∧ (H.step s).Loses y)
  have count := (H.step s).interval_coverage old.lower old.upper clean
  change (old.ground H).card ≤ 2*lose.card+2 at count
  have sep : Disjoint (new_.ground H) lose := Finset.disjoint_left.2 (by
    intro y small paid
    exact (before small).2 (mem_filter.1 paid).2.2.2)
  have available : new_.ground H ∪ lose ⊆ old.ground H := by
    intro y ymem
    rcases mem_union.1 ymem with earlier|loss
    · exact sub earlier
    · obtain ⟨root,lo,hi,_⟩ := mem_filter.1 loss
      exact mem_filter.2 ⟨root,lo,hi⟩
  have total := card_le_card available
  rw [card_union_of_disjoint sep] at total
  omega

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.native_span_step
