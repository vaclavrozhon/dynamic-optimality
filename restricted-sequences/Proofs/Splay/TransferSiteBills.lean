import Splay.ObservationTransfer
import Splay.ReceiptSites

/-! Concrete date-slab payments for the three cases of a repeatedly seen
unpaired resident adjacency. A closed old site determines its actual
observation, and the new calendar contains only genuine receipts. -/
namespace DequeSplay.Trace
open DequeSplay.Forest SplayAllAge
noncomputable section
namespace ResidentObservation

variable {H : DequeSplay.Trace} {X : Type*} [DecidableEq X]

structure UnpairedCut (E : Finset X) (J : TimeSlabs) (obs : X→H.ResidentObservation) : Prop where
  unique : Set.InjOn obs (↑E : Set X)
  unpaired : ∀x∈E,¬H.Capture (obs x).row (obs x).left.target (obs x).right.target
  acquire : ∀x∈E,(obs x).left.acquire ≤ J.upper (J.index (obs x).right.date)
  held : ∀x∈E,J.upper (J.index (obs x).right.date) ≤ (obs x).left.donor

theorem UnpairedCut.one {E : Finset X} {J : TimeSlabs} {obs : X→H.ResidentObservation}
    (q : UnpairedCut E J obs) (c i : Nat) :
    (E.filter (fun x=>(obs x).left.target=c ∧ J.index (obs x).right.date=i)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x mx y my
  obtain ⟨xe,xc,xi⟩:=Finset.mem_filter.mp mx
  obtain ⟨ye,yc,yi⟩:=Finset.mem_filter.mp my
  apply q.unique xe ye
  apply (obs x).unpaired_cut_injective (obs y) (cut:=J.upper i) (xc.trans yc.symm)
  · simpa only [xi] using q.acquire x xe
  · simpa only [xi] using q.held x xe
  · simpa only [yi] using q.acquire y ye
  · simpa only [yi] using q.held y ye
  · exact q.unpaired x xe
  · exact q.unpaired y ye
/-- Across every choice of high threshold and temporal partition, a fixed
final neighbor receipt has at most one old physical observation whose left
resident was already acquired strictly before the very first adjacency. -/
theorem old_before_first_unique (a b : H.ResidentObservation)
    (x y : H.NeighborTransfer) (xa : x.first=a.first) (yb : y.first=b.first)
    (same : x.final=y.final)
    (leftA : a.left.acquire<a.first.seen) (leftB : b.left.acquire<b.first.seen) : a=b := by
  have roots : a.left.target=b.left.target:=by
    calc a.left.target = a.first.donor := a.first_spec.1.symm
         _ = x.final.donor := xa ▸ x.donor.symm
         _ = y.final.donor := congrArg Receipt.donor same
         _ = b.first.donor := yb ▸ y.donor
         _ = b.left.target := b.first_spec.1
  have zs : a.right.target=b.right.target:=by
    calc a.right.target = a.first.target := a.first_spec.2.1.symm
         _ = x.final.target := xa ▸ x.target.symm
         _ = y.final.target := congrArg Receipt.target same
         _ = b.first.target := yb ▸ y.target
         _ = b.right.target := b.first_spec.2.1
  have cs : a.first.donor=b.first.donor:=a.first_spec.1.trans (roots.trans b.first_spec.1.symm)
  have ys : a.first.target=b.first.target:=a.first_spec.2.1.trans (zs.trans b.first_spec.2.1.symm)
  have clocks : a.first.seen=b.first.seen:=by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt=>a.first.earliest _ lt (by simpa only [cs,ys] using b.first.path))
    · exact Nat.le_of_not_gt (fun lt=>b.first.earliest _ lt (by simpa only [←cs,←ys] using a.first.path))
  have cr : a.left.target∈(H.atTime a.first.seen).roots:=by
    simpa only [a.first_spec.1] using (a.first.path.interior (H.ordered _ a.first.valid)).1
  have donor:=a.left.first_cut_donor_unique b.left (t:=a.first.seen) roots a.leftLive b.leftLive
    a.first_spec.2.2 (clocks.symm ▸ b.first_spec.2.2) leftA (clocks.symm ▸ leftB) cr
  have sameL:=a.left.same_pair b.left donor roots
  have sameR:=a.right.same_pair b.right (a.sameDonor.symm.trans (donor.trans b.sameDonor)) zs
  exact a.root_and_row_unique b roots (a.unique_row b sameL sameR)

end ResidentObservation
namespace NeighborTransfer
variable {H : DequeSplay.Trace}

/-- An actual surviving receipt for the old literal neighbor is the very
next permanent acquisition on this donor after the first observation.
Other ephemeral captures of this same neighbor are allowed. -/
theorem no_intermediate (a : H.NeighborTransfer) {r : H.Receipt}
    (c : r.donor=a.first.donor) (lo : a.first.seen≤r.acquire) (hi : r.acquire<a.final.acquire) : False := by
  have limit:=a.final.valid
  have endBound:=a.final.before
  have ed:=a.donor
  have name:=a.target
  have hold:=a.acquired
  have cap : H.Capture a.final.acquire a.first.donor a.first.target := by
    simpa only [ed,name] using a.final.pair
  have prior : H.Capture r.acquire a.first.donor r.target := by simpa only [c] using r.pair
  obtain ⟨_,zr,cz,_⟩:=(H.capture_path cap).interior (H.ordered _ (by omega))
  obtain ⟨_,rr,cw,_⟩:=(H.capture_path prior).interior (H.ordered _ (by omega))
  rcases Nat.lt_trichotomy r.target a.first.target with small|eq|large
  · exact H.consecutive_seals a.first.path lo (by omega) (by omega) cw small rr
  · rw [eq] at prior
    obtain ⟨u,ru,uq,far⟩:=H.far_before_recapture (by omega) (by omega) prior cap hi (by omega)
    have date:=r.tagOnCapture.1
    exact r.tagOnRelease.2.2 u (by omega) (by omega) (.inr (eq ▸ far))
  · exact H.capture_seals prior (by omega : r.acquire≤a.final.acquire) (by omega) (by omega) cz large zr

/-- This is the strongest possible new-site lag estimate when the cut
reaches the old neighbor. It holds for every finite pool, including the
entire physical calendar. -/
theorem zero_lag (a : H.NeighborTransfer) (J : TimeSlabs) (F : Finset H.Receipt)
    (old : a.first.seen≤J.upper (J.index a.first.date)) : ReceiptSites.lag F J a.final=0 := by
  classical
  have idx : J.index a.first.date≤J.index a.final.date:=
    Nat.le_of_not_gt (fun bad=>Nat.not_lt_of_ge a.lower (J.time_lt bad))
  have endAt : J.upper (J.index a.first.date)≤J.upper (J.index a.final.date) := by
    rcases Nat.lt_or_eq_of_le idx with lt|eq
    · exact Nat.le_trans (J.separates lt) (J.contains _)
    · simp [eq]
  unfold ReceiptSites.lag
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r mem
  obtain ⟨_,d,lo,hi⟩:=Finset.mem_filter.mp mem
  exact a.no_intermediate (d.trans a.donor) (by omega) hi

def trueLag (F : Finset H.Receipt) (e : H.Receipt) :=
  (F.filter (fun r=>r.donor=e.donor ∧ e.date<r.acquire ∧ r.acquire<e.acquire)).card

theorem lag_le_true {F P : Finset H.Receipt} (sub : F⊆P) (J : TimeSlabs) (e : H.Receipt) :
    ReceiptSites.lag F J e≤trueLag P e := by
  apply Finset.card_le_card
  intro r m
  obtain ⟨rf,rd,a,b⟩:=Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨sub rf,rd,Nat.lt_of_le_of_lt (J.contains _) a,b⟩

/-- The terminal-slab fiber is charged to the actual paid receipt calendar.
The old-cut and true-lag tests are literal comparisons/counts on the given
physical events. -/
def physical_end_bill {X : Type*} [DecidableEq X] (E : Finset X) (J : TimeSlabs)
    (obs : X→H.ResidentObservation) (a : X→H.NeighborTransfer)
    (oldCut : ResidentObservation.UnpairedCut E J obs)
    (agrees : ∀x∈E,(a x).first=(obs x).first)
    (unchanged : ∀x∈E,(a x).first.date=(obs x).right.date)
    (P : Finset H.Receipt) (donors : Finset Nat) (C k K : Nat) (positive : 0<k)
    (inPool : ∀x∈E,(a x).final∈P)
    (short : ∀x∈E,J.upper (J.index (a x).first.date)<(a x).first.seen → trueLag P (a x).final<k)
    (light : ∀x∈E,(H.farTimes (a x).final.target).length≤K)
    (row : ∀x∈E,(a x).first.donor∈donors)
    (column : ∀x∈E,J.index (a x).final.date<C) :
    FiberReceipt E (Nat×Nat)
      ((k+1)*((5*DequeHorizontal.chunkCoefficient)*((K+2)*max donors.card C)+donors.card)) 2 := by
  classical
  let F:=E.image (fun x=>(a x).final)
  have pool : F⊆P := by
    intro e m;obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp m;exact inPool x xm
  have sl : ∀e∈F,ReceiptSites.lag F J e<k := by
    intro e em
    obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp em
    by_cases late : J.upper (J.index (a x).first.date)<(a x).first.seen
    · exact Nat.lt_of_le_of_lt (lag_le_true pool J _) (short x xm late)
    · simpa only [(a x).zero_lag J F (Nat.le_of_not_gt late)] using positive
  have paid:=ReceiptSites.budget F J donors C k K sl
    (by intro e m;obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp m;exact light x xm)
    (by intro e m;obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp m;rw [(a x).donor];exact row x xm)
    (by intro e m;obtain ⟨x,xm,rfl⟩:=Finset.mem_image.mp m;exact column x xm)
  apply end_bill J a E (ReceiptSites.sites F J) _ 1 paid
  · intro x xm
    apply Finset.mem_image.mpr
    exact ⟨(a x).final,Finset.mem_image_of_mem _ xm,Prod.ext (a x).donor rfl⟩
  · intro c i
    apply (Finset.card_le_card (t:=E.filter (fun x=>(obs x).left.target=c ∧ J.index (obs x).right.date=i)) ?_).trans (oldCut.one c i)
    intro x mem
    obtain ⟨xe,d,h⟩:=Finset.mem_filter.mp mem
    have donor:=(obs x).first_spec.1
    exact Finset.mem_filter.mpr ⟨xe,by simpa [agrees x xe,donor] using d,by simpa [unchanged x xe] using h⟩

/-- Concrete last-neighbor case, with no assumed bound on observation
multiplicities. One closed old site and one last initial tag suffice. -/
def physical_last_bill {X : Type*} [DecidableEq X] (E : Finset X) (J : TimeSlabs)
    (obs : X→H.ResidentObservation) (oldCut : ResidentObservation.UnpairedCut E J obs)
    (unchanged : ∀x∈E,(obs x).first.date=(obs x).right.date)
    (last : ∀x∈E,(obs x).first.Last) (donors : Finset Nat)
    (row : ∀x∈E,(obs x).left.target∈donors) : FiberReceipt E Nat donors.card 1 := by
  classical
  apply last_bill J (fun x=>(obs x).first) E donors _ 1 (Nat.le_refl _)
    (by intro x m;rw [(obs x).first_spec.1];exact row x m) last
  intro c i
  apply (Finset.card_le_card (t:=E.filter (fun x=>(obs x).left.target=c ∧ J.index (obs x).right.date=i)) ?_).trans (oldCut.one c i)
  intro x xm
  obtain ⟨xe,dc,dt⟩:=Finset.mem_filter.mp xm
  exact Finset.mem_filter.mpr ⟨xe,(obs x).first_spec.1 ▸ dc,by simpa only [unchanged x xe] using dt⟩

end NeighborTransfer
end
end DequeSplay.Trace
