import Splay.TransferSiteBills

/-! Sparse-row rectangle for genuine changed neighbor tags, and its
application to literal old-cut observations. -/
namespace DequeSplay.Trace
open SplayAllAge
noncomputable section
namespace NeighborSites

def rowRank (A : Finset Nat) (s : Nat) := (A.filter (· < s)).card

theorem rowRank_mono (A : Finset Nat) : Monotone (rowRank A) := by
  intro x y le
  apply Finset.card_le_card
  intro t m
  obtain ⟨inA,small⟩:=Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨inA,Nat.lt_of_lt_of_le small le⟩

theorem rowRank_strict (A : Finset Nat) {x y : Nat} (m : x∈A) (lt : x<y) :
    rowRank A x<rowRank A y := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro t mem
    obtain ⟨inA,small⟩:=Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨inA,Nat.lt_trans small lt⟩
  · intro sub
    have := Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨m,lt⟩))
    omega

theorem rowRank_inRange (A : Finset Nat) {x : Nat} (m : x∈A) : rowRank A x<A.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro sub
  have := (Finset.mem_filter.mp (sub m)).2
  omega

theorem budget {H : DequeSplay.Trace} (sites : Finset (Nat×Nat)) (A : Finset Nat)
    (J : TimeSlabs) (K C : Nat)
    (hit : ∀p∈sites,p.1∈A ∧ p.2<C ∧ ∃e : H.NeighborMark,
      e.donor=p.1 ∧ J.index e.date=p.2 ∧ (H.farTimes e.target).length≤K) :
    sites.card≤DequeSoft.coefficient*((K+2)*max A.card C) := by
  classical
  apply Nat.le_trans _ (H.neighborMatrix_budget K A.card C (rowRank A) J.index
    (fun h=>Nat.lt_of_not_ge (fun le=>Nat.not_lt_of_ge (rowRank_mono A le) h)) (fun h=>J.time_lt h))
  apply ReceiptGrid.encode
  · intro p member
    obtain ⟨pa,pc,e,ed,ef,small⟩:=hit p member
    refine ⟨rowRank_inRange _ pa,pc,?_⟩
    change decide (∃e : H.NeighborMark, rowRank A e.donor=rowRank A p.1 ∧
      J.index e.date=p.2 ∧ (H.farTimes e.target).length≤K) = true
    exact decide_eq_true ⟨e,congrArg (rowRank A) ed,ef,small⟩
  · intro p pm q qm eq
    rcases Nat.lt_trichotomy p.1 q.1 with lt|done|gt
    · have := rowRank_strict A (hit _ pm).1 lt
      omega
    · exact done
    · have := rowRank_strict A (hit _ qm).1 gt
      omega

end NeighborSites
namespace ResidentObservation
variable {H : DequeSplay.Trace} {X : Type*} [DecidableEq X]

/-- A genuinely changed neighbor tag on an unpaired closed-cut observation
is a sparse light soft-oscillator site, with physical fiber size one. -/
def changed_bill (E : Finset X) (J : TimeSlabs) (obs : X→H.ResidentObservation)
    (oldCut : UnpairedCut E J obs) (A : Finset Nat) (K C : Nat)
    (changed : ∀x∈E,∃e : H.NeighborMark,e.donor=(obs x).left.target ∧
      e.target=(obs x).right.target ∧ e.date=(obs x).right.date)
    (light : ∀x∈E,(H.farTimes (obs x).right.target).length≤K)
    (hosts : ∀x∈E,(obs x).left.target∈A)
    (dates : ∀x∈E,J.index (obs x).right.date<C) :
    FiberReceipt E (Nat×Nat) (DequeSoft.coefficient*((K+2)*max A.card C)) 1 := by
  classical
  let code (x : X):=((obs x).left.target,J.index (obs x).right.date)
  refine ⟨E.image code,code,fun _ m=>Finset.mem_image_of_mem _ m,?_,?_⟩
  · apply NeighborSites.budget _ A J K C
    intro p pm
    obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp pm
    obtain ⟨e,d,y,dt⟩:=changed x xm
    exact ⟨hosts _ xm,dates _ xm,e,d,congrArg J.index dt,y ▸ light _ xm⟩
  · rintro ⟨c,i⟩ _
    simpa only [code,Prod.mk.injEq] using oldCut.one c i

end ResidentObservation
end
end DequeSplay.Trace
