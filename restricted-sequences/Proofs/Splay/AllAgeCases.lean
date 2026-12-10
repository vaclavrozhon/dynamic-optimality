import Splay.NeighborCalendar

/-! Local operational facts for the all-active-round signed counting argument.
Residence permits parking. It stops at the first loss or individual far event
after the donor died. Labels are the literal death dates in the physical trace. -/
namespace DequeSplay
open Forest
namespace Forest

theorem paired_or_left_loses (pre C Z post : Forest) (c z : Nat) :
    (c,z)∈(pre++cons c C (cons z Z post)).links ∨
    ∃q, (q,c)∈(pre++cons c C (cons z Z post)).links := by
  induction pre using pairOff.induct with
  | case1 => exact .inl (by simp [links])
  | case2 x X => exact .inr ⟨x,by simp [links]⟩
  | case3 x X y Y rest ih =>
    rcases ih with h|⟨q,h⟩
    · exact .inl (by simp [links,h])
    · exact .inr ⟨q,by simp [links,h]⟩

end Forest
namespace Trace

theorem adjacent_pop_outcome (H : Trace) {t c z}
    (valid : t<H.n) (pop : H.op t=.pop t) (adj : (H.atTime t).Consecutive c z) :
    c=t ∨ H.Capture t c z ∨ ∃q,H.Capture t q c := by
  obtain ⟨pre,C,Z,endList,state⟩ := adj
  have step := H.step t valid
  rw [pop] at step
  obtain ⟨_,kids,rest,head,_⟩ := step.next_pop
  cases pre with
  | nil =>
    rw [state] at head
    exact .inl (Forest.cons.inj head).1
  | cons q Q pre =>
    have pairs : H.pairs t=(pre++cons c C (cons z Z endList)).links := by
      simp [pairs,pop,state]
    simpa [Capture,pairs] using (Or.inr (a:=c=t) (paired_or_left_loses pre C Z endList c z))

namespace Receipt
variable {H : Trace}

def residentAt (e : H.Receipt) (t : Nat) : Prop :=
  e.donor<t ∧ t≤H.n ∧ ∀s, e.donor<s → s<t →
    ¬(H.op s).Far e.target ∧ ∀q, ¬H.Capture s q e.target

theorem edge_through (e : H.Receipt) {t : Nat} (started : e.acquire<t) (held : t≤e.donor) :
    (e.donor,e.target)∈(H.atTime t).edges := by
  have before := e.before
  have valid := e.valid
  have date := e.tagOnCapture.1
  have no := e.tagOnRelease.2.2
  have first := (H.capture_installs (by omega) e.pair).2
  exact interval_induction (P:=fun u=>(e.donor,e.target)∈(H.atTime u).edges)
    (by omega : e.acquire+1≤t) first (fun u lo hi eg=>
      (H.step u (by omega)).keep_edge eg (by omega)
        (fun hit=>no _ (by omega) (by omega) (.inr hit)))

theorem hidden_while_held (e : H.Receipt) {t} (early : e.acquire<t) (late : t≤e.donor) :
    e.target∉(H.atTime t).roots := by
  obtain ⟨C,own,m⟩ := edge_owner (e.edge_through early late)
  apply root_not_below (H.ordered t (by have := e.valid; omega)) own (root_mem m)

theorem next_acquisition (a b : H.Receipt) (target : a.target=b.target) (lt : a.donor<b.donor) :
    a.donor<b.acquire := by
  have av := a.valid
  have bv := b.valid
  have earlyA := a.before
  have earlyB := b.before
  have atA := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have atB := ((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  rcases Nat.lt_trichotomy a.acquire b.acquire with ab|eq|ba
  · exact Nat.lt_of_not_ge (fun overlap=> a.hidden_while_held ab overlap (target ▸ atB))
  · have pairB : H.Capture a.acquire b.donor a.target := by simpa [eq,target] using b.pair
    have same := H.capture_donor_unique (by omega) a.pair pairB
    omega
  · exact (b.hidden_while_held ba (by omega) (target ▸ atA)).elim

/-- One closed operation-date cut has at most one donor storing any target.
In particular, an acquisition exactly at the slab end needs no second choice. -/
theorem donor_at_cut (a b : H.Receipt) {cut} (target : a.target=b.target)
    (al : a.acquire≤cut) (ar : cut≤a.donor) (bl : b.acquire≤cut) (br : cut≤b.donor) :
    a.donor=b.donor := by
  rcases Nat.lt_trichotomy a.donor b.donor with lt|eq|lt
  · have := a.next_acquisition b target lt; omega
  · exact eq
  · have := b.next_acquisition a target.symm lt; omega

theorem resident_before (e : H.Receipt) {s t : Nat} (r : e.residentAt t)
    (old : e.donor<s) (st : s≤t) : e.residentAt s := by
  obtain ⟨_,val,no⟩ := r
  exact ⟨old,by omega,fun u lo hi=>no u lo (by omega)⟩

theorem resident_back_to_root (e : H.Receipt) {s t : Nat} (r : e.residentAt t)
    (st : s≤t) (a : e.acquire<s) (root : e.target∈(H.atTime s).roots) :
    e.residentAt s := by
  exact e.resident_before r (Nat.lt_of_not_ge (fun hold=>e.hidden_while_held a hold root)) st

theorem resident_donor_unique (a b : H.Receipt) {t}
    (target : a.target=b.target) (ar : a.residentAt t) (br : b.residentAt t) :
    a.donor=b.donor := by
  have small (x y : H.Receipt) (same : x.target=y.target) (r : x.residentAt t)
      (before : y.donor<t) : ¬x.donor<y.donor := by
    intro lt
    have when := x.next_acquisition y same lt
    have yA := y.before
    exact (r.2.2 y.acquire when (by omega)).2 y.donor (by simpa [same] using y.pair)
  have := small a b target ar br.1
  have := small b a target.symm br ar.1
  omega

/-- In the early-cut alternative for the first ever c,z encounter, every
bilateral threshold uses the same actual old donor. -/
theorem first_cut_donor_unique (a b : H.Receipt) {u v t : Nat}
    (target : a.target=b.target) (ar : a.residentAt u) (br : b.residentAt v)
    (au : t≤u) (bv : t≤v) (ao : a.acquire<t) (bo : b.acquire<t)
    (root : a.target∈(H.atTime t).roots) : a.donor=b.donor :=
  a.resident_donor_unique b target (a.resident_back_to_root ar au ao root)
    (b.resident_back_to_root br bv bo (target ▸ root))

theorem capture_order_same_donor (a b : H.Receipt) (owner : a.donor=b.donor)
    (keys : a.target<b.target) : a.acquire<b.acquire := by
  have va := a.valid; have vb := b.valid
  have beforeA := a.before; have beforeB := b.before
  have above := a.target_after
  have visible := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  exact Nat.lt_of_not_ge (fun bad=>H.capture_seals b.pair bad (by omega) (by omega)
    (by omega) keys visible)

theorem resident_tag (e : H.Receipt) {t} (res : e.residentAt t)
    (live : e.target∈(H.atTime t).labels) : H.Tag t e.target e.date := by
  have val := res.2.1
  have stop := H.live_before_death val live
  have lo := e.tagOnRelease.1
  have past := e.tagOnRelease.2.2
  refine ⟨by have := res.1; omega,e.tagOnRelease.2.1,?_⟩
  intro s fs st event
  by_cases old : s≤e.donor
  · exact past _ fs (by omega) event
  · rcases event with born|far
    · have atS := H.survives_until (by omega : e.donor+1≤s) (by omega)
        (root_mem e.released) (by omega)
      exact ((H.step s (by omega)).born (Or.inl born)).2.1 atS
    · exact (res.2.2 s (by omega) st).1 far

theorem same_pair (a b : H.Receipt) (owner : a.donor=b.donor) (name : a.target=b.target) : a=b := by
  have va := a.valid; have vb := b.valid
  have ba := a.before; have bb := b.before
  have ar := ((H.capture_path a.pair).interior (H.ordered _ (by omega))).2.1
  have br := ((H.capture_path b.pair).interior (H.ordered _ (by omega))).2.1
  have same : a.acquire=b.acquire := by
    rcases Nat.lt_trichotomy a.acquire b.acquire with lt|eq|lt
    · exact (a.hidden_while_held lt (by omega) (name ▸ br)).elim
    · exact eq
    · exact (b.hidden_while_held lt (by omega) (name ▸ ar)).elim
  have tag := H.tag_unique a.tagOnCapture (show H.Tag a.acquire a.target b.date by
    simpa [same,name] using b.tagOnCapture)
  cases a; cases b
  simp_all

end Receipt

/-- A real, pre-pop adjacency of two uninterrupted residents of the same release. -/
structure ResidentObservation (H : Trace) where
  left : H.Receipt
  right : H.Receipt
  sameDonor : left.donor=right.donor
  row : Nat
  leftLive : left.residentAt row
  rightLive : right.residentAt row
  pop : H.op row=.pop row
  adjacent : (H.atTime row).Consecutive left.target right.target

namespace ResidentObservation
variable {H : Trace}

theorem ordered (a : H.ResidentObservation) : a.left.target<a.right.target :=
  (a.adjacent.interior (H.ordered _ a.leftLive.2.1)).2.2.1

theorem captures_ordered (a : H.ResidentObservation) : a.left.acquire<a.right.acquire :=
  a.left.capture_order_same_donor a.right a.sameDonor a.ordered

theorem observed_tag (a : H.ResidentObservation) : H.Tag a.row a.right.target a.right.date :=
  a.right.resident_tag a.rightLive (root_mem (a.adjacent.interior
    (H.ordered _ a.leftLive.2.1)).2.1)

theorem row_lt_bound (a : H.ResidentObservation) : a.row<H.n := by
  have bound := a.leftLive.2.1
  have root := (a.adjacent.interior (H.ordered _ bound)).1
  have after := H.live_before_death bound (root_mem root)
  have death := (H.exact_death bound (root_mem root)).1
  omega

/-- An unpaired left resident is the deleted source or loses to its predecessor. -/
theorem unpaired_exit (a : H.ResidentObservation)
    (unpaired : ¬H.Capture a.row a.left.target a.right.target) :
    a.left.target=a.row ∨ ∃q,H.Capture a.row q a.left.target := by
  rcases H.adjacent_pop_outcome a.row_lt_bound a.pop a.adjacent with h|h|h
  · exact .inl h
  · exact (unpaired h).elim
  · exact .inr h

theorem no_later_unpaired (a b : H.ResidentObservation)
    (same : a.left=b.left) (later : a.row<b.row)
    (unpaired : ¬H.Capture a.row a.left.target a.right.target) : False := by
  have own := a.leftLive.1
  have leftB : a.left.residentAt b.row := same ▸ b.leftLive
  rcases a.unpaired_exit unpaired with death|⟨q,lost⟩
  · have br := (b.adjacent.interior (H.ordered _ b.leftLive.2.1)).1
    have life := H.live_before_death b.leftLive.2.1 (root_mem br)
    rw [←same,death] at life
    omega
  · exact ((leftB.2.2 a.row own later).2 q) lost

/-- A fixed ordered triple p,c,z occurs on at most one actual pop. -/
theorem unique_row (a b : H.ResidentObservation)
    (left : a.left=b.left) (right : a.right=b.right) : a.row=b.row := by
  have cannot (u v : H.ResidentObservation) (l : u.left=v.left) (r : u.right=v.right)
      (later : u.row<v.row) : False := by
    by_cases paired : H.Capture u.row u.left.target u.right.target
    · have alive : u.right.residentAt v.row := r ▸ v.rightLive
      exact (alive.2.2 u.row u.rightLive.1 later).2 _ paired
    · exact u.no_later_unpaired v l later paired
  exact Nat.le_antisymm (Nat.le_of_not_gt (cannot b a left.symm right.symm))
    (Nat.le_of_not_gt (cannot a b left right))

theorem extent {a b : H.ResidentObservation} (left : a.left=b.left)
    (right : a.right=b.right) (row : a.row=b.row) : a=b := by
  cases a; cases b; simp_all

theorem keys_determine (a b : H.ResidentObservation)
    (p : a.left.donor=b.left.donor) (c : a.left.target=b.left.target)
    (z : a.right.target=b.right.target) : a=b := by
  have l := a.left.same_pair b.left p c
  have r := a.right.same_pair b.right (a.sameDonor.symm.trans (p.trans b.sameDonor)) z
  exact extent l r (a.unique_row b l r)

theorem root_and_row_unique (a b : H.ResidentObservation)
    (name : a.left.target=b.left.target) (eq : a.row=b.row) : a=b := by
  have resident : b.left.residentAt a.row := eq ▸ b.leftLive
  have donor := a.left.resident_donor_unique b.left name a.leftLive resident
  have between : (H.atTime a.row).Consecutive a.left.target b.right.target := by
    rw [eq,name]; exact b.adjacent
  have m := H.consecutive_successor_mono a.adjacent between (Nat.le_refl _) a.leftLive.2.1
  have n := H.consecutive_successor_mono between a.adjacent (Nat.le_refl _) a.leftLive.2.1
  exact a.keys_determine b donor name (Nat.le_antisymm m n)

/-- For each center c and operation-date cut in which its current donor held
c, there is at most one unpaired c,z observation. -/
theorem unpaired_cut_injective (a b : H.ResidentObservation) {cut}
    (name : a.left.target=b.left.target)
    (ac : a.left.acquire≤cut) (ap : cut≤a.left.donor)
    (bc : b.left.acquire≤cut) (bp : cut≤b.left.donor)
    (unA : ¬H.Capture a.row a.left.target a.right.target)
    (unB : ¬H.Capture b.row b.left.target b.right.target) : a=b := by
  have owner := a.left.donor_at_cut b.left name ac ap bc bp
  have l := a.left.same_pair b.left owner name
  have ab : a.row≤b.row := Nat.le_of_not_gt (fun lt=>b.no_later_unpaired a l.symm lt unB)
  have ba : b.row≤a.row := Nat.le_of_not_gt (fun lt=>a.no_later_unpaired b l lt unA)
  exact a.root_and_row_unique b name (Nat.le_antisymm ab ba)

/-- A new physical pair c→z represented by its durable receipt determines
the one old donor of this matching occurrence. -/
theorem paired_recapture_unique (a b : H.ResidentObservation) (ea eb : H.Receipt)
    (aC : ea.donor=a.left.target) (aZ : ea.target=a.right.target)
    (atA : ea.acquire=a.row) (bC : eb.donor=b.left.target)
    (bZ : eb.target=b.right.target) (atB : eb.acquire=b.row)
    (c : a.left.target=b.left.target) (z : a.right.target=b.right.target) : a=b := by
  have same := ea.same_pair eb (aC.trans (c.trans bC.symm)) (aZ.trans (z.trans bZ.symm))
  have dates := congrArg Receipt.acquire same
  exact a.root_and_row_unique b c (atA.symm.trans (dates.trans atB))

end ResidentObservation
end Trace
end DequeSplay
