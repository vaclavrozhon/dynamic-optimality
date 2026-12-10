import Splay.PassiveCompiler
import Splay.RelaxedTailTrace
import Mathlib.Tactic

/-! A single nonempty-matching defect meter shared by raw tree events
and the fully dated forest trace. It vanishes on passive rows, also
when a passive minimum splice traverses a long preexisting spine. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.Forest DequeSplay.Relaxed
open DequeSplay.RightCompiler DequeSplay.RootPreparation Finset Classical
noncomputable section

def meter (a : Forest) (L : List (Nat×Nat)) : Nat := if L=[] then 0 else a.roots.length-1-2*L.length

def eventMeter (e : Event) := meter (encode e.before) e.links

def wordMeter (w : List Event) := (w.map eventMeter).sum

def datedMeter (d : DatedEvent) := meter d.before d.links

def actualMeter {q : Nat} (H : Trace q) := ((List.range H.n).map (fun t=>meter (H.atTime t) (H.pairs t))).sum

/-- This is the independent variable-width ordered-forest theorem from
the ordinary Splay one-arm manuscript. The geometric conversion below
keeps this single subsidiary hypothesis explicit. -/
def Summable (C : Nat) := ∀q,∀H : Trace q,H.cost≤C*(H.n+actualMeter H)

theorem meter_le {e : Event} {q : Nat} (paid : e.Paid q) : eventMeter e≤q := by
  unfold eventMeter meter
  split
  · omega
  · rename_i non
    have width := paid non
    omega

theorem meter_word1 {s t : Tree} {w : List Event} (h : Run 1 s w t) : wordMeter w≤w.length := by
  induction h with
  | nil => simp [wordMeter]
  | @cons e es t ok raw ih =>
    have one := meter_le (Event.paid_of_legal ok)
    simp only [wordMeter,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem wordMeter_append (v w : List Event) : wordMeter (v++w)=wordMeter v+wordMeter w := by simp [wordMeter]

theorem meter_rename (a : Forest) (L : List (Nat×Nat)) (f : Nat→Nat) :
    meter (a.rename f) (L.map (fun p=>(f p.1,f p.2)))=meter a L := by
  unfold meter
  cases L <;> simp [Forest.rename_roots]

theorem date_meter (i : Nat) (w : List Event) :
    ((dateEvents i w).map datedMeter).sum=wordMeter w := by
  induction w generalizing i with
  | nil => rfl
  | cons e w ih =>
    simp only [dateEvents,List.map_cons,List.sum_cons,wordMeter]
    rw [show ((dateEvents (i+1) w).map datedMeter).sum=wordMeter w from ih _]
    exact congrArg (·+wordMeter w) (meter_rename ..)

theorem trace_meter {q : Nat} {w : List DatedEvent} (h : DatedRun q 0 .nil w .nil) :
    actualMeter h.trace=(w.map datedMeter).sum := by
  change ((List.range w.length).map (fun i=>meter (datedState .nil w i) ((w[i]?.map DatedEvent.links).getD []))).sum=_
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have v : i<w.length := by simpa using hj
    simp [v,h.before_event v,datedMeter]

theorem raw_bound {C q : Nat} (bound : Summable C) {w : List Event} (r : Run q .nil w .nil) :
    fees w≤C*(w.length+wordMeter w) := by
  have h := clock_run r (by simp [Tree.Ordered,Tree.inorder]) rfl 0
  have budget := bound q h.trace
  rw [h.trace_cost,dateEvents_fees, trace_meter h,date_meter] at budget
  change fees w≤C*((dateEvents 0 w).length+wordMeter w) at budget
  simpa only [dateEvents_len] using budget

theorem near_meter (m : NearMatch) :
    eventMeter (.near m)=if m.pairs=0 then 0 else m.singles := by
  unfold eventMeter meter
  by_cases empty : m.pairs=0
  · have no : (Event.near m).links=[] := List.length_eq_zero_iff.1 (m.spine_pairs.trans empty)
    simp only [no,empty,↓reduceIte]
  · have non : (Event.near m).links≠[] := fun eq=>empty (m.spine_pairs.symm.trans (congrArg List.length eq))
    change m.spine.links≠[] at non
    simp only [non,empty,↓reduceIte,Event.before,Event.links,m.source_shape,roots,List.length_cons,m.spine_pairs]
    have width := m.spine.match_width
    rw [m.spine_singles,m.spine_pairs] at width
    omega

#print axioms raw_bound
#print axioms near_meter
end
end SplayLaminar.ArmWord
