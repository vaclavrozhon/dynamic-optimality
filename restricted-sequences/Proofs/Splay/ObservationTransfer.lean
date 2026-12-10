import Splay.NeighborTransfer
import Splay.AllAgeCases
import Splay.AllAgeGroup

/-! Actual resident observations use either a previously seen promotion, a
single last-neighbor cell, or a durable captured neighbor. For a fixed end
site, the transfer receives at most twice the cross-cut source multiplicity. -/
namespace DequeSplay.Trace
namespace ResidentObservation
variable {H : DequeSplay.Trace}

private theorem has_first (a : H.ResidentObservation) :
    ∃o : H.NeighborOrigin,o.donor=a.left.target ∧ o.target=a.right.target ∧ o.seen≤a.row :=
  H.neighbor_origin a.leftLive.2.1 a.adjacent

noncomputable def first (a : H.ResidentObservation) : H.NeighborOrigin := Classical.choose (has_first a)

theorem first_spec (a : H.ResidentObservation) :
    a.first.donor=a.left.target ∧ a.first.target=a.right.target ∧ a.first.seen≤a.row :=
  Classical.choose_spec (has_first a)

theorem neighbor_cases (a : H.ResidentObservation) :
    (∃e : H.NeighborMark,e.donor=a.left.target ∧ e.target=a.right.target ∧ e.date=a.right.date) ∨
    (a.first.date=a.right.date ∧
      (a.first.Last ∨ ∃e : H.NeighborTransfer,e.first=a.first ∧
        ∀ (other : H.Receipt), other.donor = a.left.target → a.first.seen ≤ other.acquire → other.acquire < e.final.acquire → False)) := by
  obtain ⟨d,y,_⟩:=a.first_spec
  have old := a.first.classify (by simpa only [d,y] using a.adjacent) a.leftLive.2.1
    (by simpa only [y] using a.observed_tag)
  rcases old with eq|⟨e,ed,ey,ef⟩
  · refine .inr ⟨eq.symm,?_⟩
    rcases a.first.last_or_transfer with last|⟨e,first,no⟩
    · exact .inl last
    · exact .inr ⟨e,first,by simpa [d] using no⟩
  · exact .inl ⟨e,ed.trans d,ey.trans y,ef⟩

end ResidentObservation

namespace NeighborTransfer
open SplayAllAge
variable {H : DequeSplay.Trace} {X : Type*}

/-- Construction of the transfer-case site bill. Its final sites are the
occupied genuine donor/slab cells; each input cell (donor,original slab)
has an independently established cross-cut multiplicity M. -/
noncomputable def end_bill [DecidableEq X] (J : TimeSlabs) (data : X→H.NeighborTransfer) (E : Finset X)
    (sites : Finset (Nat×Nat)) (n M : Nat) (paid : sites.card≤n)
    (inSites : ∀x∈E,((data x).first.donor,J.index (data x).final.date)∈sites)
    (crossCut : ∀c i,
      (E.filter (fun x=>(data x).first.donor=c ∧ J.index (data x).first.date=i)).card≤M) :
    FiberReceipt E (Nat×Nat) n (2*M) := by
  classical
  let code (x : X):=( (data x).first.donor,J.index (data x).final.date)
  refine ⟨sites,code,inSites,paid,?_⟩
  rintro ⟨c,b⟩ _
  let localRows:=E.filter (fun x=>code x=(c,b))
  let initial (x : X):=J.index (data x).first.date
  let cols:=localRows.image initial
  have colBound : cols.card≤2 := by
    rw [←Finset.length_toList]
    apply last_column_bound J c b cols.toList cols.nodup_toList
    intro i mi
    obtain ⟨x,xm,eq⟩:=Finset.mem_image.mp (Finset.mem_toList.mp mi)
    obtain ⟨_,site⟩:=Finset.mem_filter.mp xm
    exact ⟨data x,congrArg Prod.fst site,congrArg Prod.snd site,eq⟩
  have cap : ∀i∈cols,(localRows.filter (fun x=>initial x=i)).card≤M := by
    intro i _
    apply (Finset.card_le_card (t:=E.filter (fun x=>(data x).first.donor=c ∧ initial x=i)) ?_).trans (crossCut c i)
    intro x mem
    obtain ⟨xm,eq⟩:=Finset.mem_filter.mp mem
    obtain ⟨xe,site⟩:=Finset.mem_filter.mp xm
    exact Finset.mem_filter.mpr ⟨xe,congrArg Prod.fst site,eq⟩
  exact two_stage_fiber localRows initial cols 2 M (fun x h=>Finset.mem_image_of_mem _ h) colBound cap

/-- The last distinct neighbor has one initial tag per donor, so a last
cell consumes only the original cross-cut multiplicity. -/
noncomputable def last_bill [DecidableEq X] (J : TimeSlabs) (take : X→H.NeighborOrigin) (E : Finset X)
    (sites : Finset Nat) (n M : Nat) (paid : sites.card≤n)
    (inSites : ∀x∈E,(take x).donor∈sites) (final : ∀x∈E,(take x).Last)
    (crossCut : ∀c i,(E.filter (fun x=>(take x).donor=c ∧ J.index (take x).date=i)).card≤M) :
    FiberReceipt E Nat n M := by
  classical
  refine ⟨sites,fun x=>(take x).donor,inSites,paid,?_⟩
  intro c _
  let L:=E.filter (fun x=>(take x).donor=c)
  by_cases none : L=∅
  · change L.card≤M
    simp [none]
  obtain ⟨w,wm⟩:=Finset.nonempty_iff_ne_empty.mpr none
  obtain ⟨we,wc⟩:=Finset.mem_filter.mp wm
  apply (Finset.card_le_card (t:=E.filter (fun x=>(take x).donor=c ∧ J.index (take x).date=J.index (take w).date)) ?_).trans (crossCut c _)
  intro x xm
  obtain ⟨xe,xc⟩:=Finset.mem_filter.mp xm
  have tags:=((take x).last_unique_tag (take w) (final x xe) (final w we) (xc.trans wc.symm)).2
  exact Finset.mem_filter.mpr ⟨xe,xc,congrArg J.index tags⟩

end NeighborTransfer
end DequeSplay.Trace
