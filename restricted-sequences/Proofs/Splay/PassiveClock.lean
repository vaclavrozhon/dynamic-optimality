import Splay.PassiveLag
import Splay.RelaxedClock

/-! Operational event widths depend only on the physical input forest
and its chosen links. Dated execution preserves these two lengths. -/
namespace DequeSplay.Relaxed
open Forest
variable {q : Nat}

def Event.Paid (e : Event) (q : Nat) :=
  e.links≠[] → (encode e.before).roots.length≤2*e.links.length+q+1

theorem Event.paid_of_legal {e : Event} (h : e.Legal q) : e.Paid q := by
  intro non
  cases e with
  | native t a =>
    have pos : 1≤q:=h.1
    cases a with
    | push k | pushMax k | shift k => exact (non rfl).elim
    | pop k =>
      change (encode t).roots.length≤2*(Event.native t (.pop k)).links.length+q+1
      cases et : encode t with
      | nil => exact Nat.zero_le _
      | cons x X R =>
        have clean := (SpineMatch.standard R).physical_rowsize
        have lim := SpineMatch.standard_singles R
        simp only [SpineMatch.standard_before,SpineMatch.standard_links] at clean
        simp only [Event.links,et,roots,List.length_cons]
        omega
  | near m =>
    have lim : m.spine.singles≤q := by simpa using (show m.singles≤q from h)
    have size:=m.spine.physical_rowsize
    simp only [Event.before,Event.links,m.source_shape,roots,List.length_cons]
    omega

theorem Run.event_legal {s t w} (run : Run q s w t) {e : Event} (inside : e∈w) : e.Legal q := by
  induction run with
  | nil => simp at inside
  | cons head _ ih => rcases List.mem_cons.mp inside with rfl|m; exact head;exact ih m

theorem Run.widen {p s t w} (run : Run q s w t) (qp : q≤p) : Run p s w t := by
  induction run with
  | nil => exact .nil _
  | @cons e words t first _ ih =>
    apply Run.cons _ ih
    cases e with
    | near m => exact Nat.le_trans (show m.singles≤q from first) qp
    | native T a => exact ⟨Nat.le_trans first.1 qp,first.2⟩

theorem DatedRun.before_event {i s w t} (run : DatedRun q i s w t) {j} (ok : j<w.length) :
    datedState s w j=w[j].before := by
  induction run generalizing j with
  | nil=>simp at ok
  | cons _ _ ih=>cases j with
    | zero => rfl
    | succ j => exact ih (by simpa using ok)

theorem dateEvents_paid {w : List Event} (ok : ∀e∈w,e.Paid q) (i : Nat) {d : DatedEvent}
    (member : d∈dateEvents i w) (non : d.links≠[]) :
    d.before.roots.length≤2*d.links.length+q+1 := by
  induction w generalizing i with
  | nil=>simp [dateEvents] at member
  | cons e w ih=>
    rcases List.mem_cons.mp member with rfl|after
    · have shape:=ok _ List.mem_cons_self (fun empt=>by simp [empt] at non)
      simpa [Forest.rename_roots] using shape
    · exact ih (fun a ma=>ok a (List.mem_cons_of_mem _ ma)) (i+1) after

theorem Run.dated_paid {ambient w} (run : Run ambient .nil w .nil) (ok : ∀e∈w,e.Paid q) :
    ∃H:Trace ambient,H.n=w.length ∧ H.cost=fees w ∧ H.PaidWidth q := by
  let dates:=dateEvents 0 w
  let r:=clock_run run (by simp [Tree.Ordered,Tree.inorder]) rfl 0
  refine ⟨r.trace,dateEvents_len _ _,r.trace_cost.trans (dateEvents_fees _ _),?_⟩
  intro j valid non
  change j<dates.length at valid
  change ((dates[j]?).map DatedEvent.links).getD []≠[] at non
  change (datedState .nil dates j).roots.length≤2*(((dates[j]?).map DatedEvent.links).getD []).length+q+1
  have be : datedState .nil dates j=dates[j].before := r.before_event valid
  rw [be]
  simp only [List.getElem?_eq_getElem valid,Option.map_some,Option.getD_some] at non ⊢
  exact dateEvents_paid ok 0 (List.getElem_mem valid) non

end DequeSplay.Relaxed
