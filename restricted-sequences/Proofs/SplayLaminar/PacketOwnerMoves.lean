import SplayLaminar.PacketStarts
import SplayLaminar.PacketNearHolder
import SplayLaminar.CappedPhysicalHolder

/-! The only effective changes in a surviving name's real lower ancestor
on a minimum operation are capture of a previously free root and release of
a child of the literal deleted source. -/
namespace SplayLaminar.Packet
open SplayTraversal.Fringe DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler SplayLaminar.Arm.Capped

theorem holder_value {t : Tree} {p o : Option Nat} {y : Nat} (ord:t.Ordered)
    (seen:(y,o)∈holders p t) : o=smaller y p t := by
  induction t generalizing p with
  | nil => simp [holders] at seen
  | node k l r il ir =>
    obtain ⟨ol,orr,_,_⟩:=node_bounds ord
    obtain ⟨low,high,eq⟩:=holder_direction ord seen
    rcases lt_trichotomy y k with lt|same|gt
    · simpa [smaller,lt,lt.ne] using il ol (low lt)
    · simpa [smaller,same] using eq same
    · simpa [smaller,gt.ne',gt.not_gt] using ir orr (high gt)

theorem holder_unique {t : Tree} {p o q : Option Nat} {y : Nat} (ord:t.Ordered)
    (old:(y,o)∈holders p t) (alt:(y,q)∈holders p t) : o=q :=
  (holder_value ord old).trans (holder_value ord alt).symm

private theorem root_value (t : Tree) (p : Option Nat) {y : Nat} {q : Option Nat}
    (present:(y,q)∈rootEdges p t) : q=p := by
  induction t with
  | nil=>simp [rootEdges] at present
  | node a l r il ir=>
    simp only [rootEdges,Multiset.mem_add,Multiset.mem_singleton] at present
    rcases present with h|h
    · exact congrArg Prod.snd h
    · exact il h

theorem captured_was_root (m : NearMatch) (p : Option Nat) {y : Nat} {q : Option Nat}
    (hit:(y,q)∈captured m) : (y,p)∈holders p m.before := by
  induction m with
  | source x r=>simp [captured] at hit
  | single a A m ih=>simp [NearMatch.before,holders,ih (by simpa [captured] using hit)]
  | pair b B a A m ih=>
    simp only [captured,Multiset.mem_add,Multiset.mem_singleton] at hit
    rcases hit with h|h
    · obtain rfl:=congrArg Prod.fst h
      simp [NearMatch.before,holders]
    · simp [NearMatch.before,holders,ih h]

private theorem prior_value (m : NearMatch) (p : Option Nat) {y : Nat} {q : Option Nat}
    (hit:(y,q)∈priorCapture p m) : q=p := by
  induction m with
  | source x r=>simp [priorCapture] at hit
  | single a A m ih=>exact ih hit
  | pair b B a A m ih=>
    simp only [priorCapture,Multiset.mem_add,Multiset.mem_singleton] at hit
    rcases hit with h|h
    · exact congrArg Prod.snd h
    · exact ih h

theorem near_owner_cases (m : NearMatch) (ord:m.before.Ordered) (p : Option Nat)
    {y : Nat} (ym:y∈m.after.inorder) {old new : Option Nat}
    (was:(y,old)∈holders p m.before) (isNow:(y,new)∈holders p m.after) :
    old=new ∨ (old=some m.sourceName ∧ new=p) ∨ (old=p ∧ (y,new)∈captured m) := by
  classical
  by_cases same:old=new
  · exact .inl same
  have post:m.after.Ordered := by
    have h:=ord
    change m.before.inorder.Pairwise (·<·) at h
    rw [m.inorder] at h
    exact (List.pairwise_cons.mp h).2
  have z:m.sourceName≠y := by
    have h:=ord
    change m.before.inorder.Pairwise (·<·) at h
    rw [m.inorder] at h
    exact Nat.ne_of_lt ((List.pairwise_cons.mp h).1 y ym)
  have invoice:=near_replace m p
  have gain :(y,new)∈holders p m.before + released m p + captured m := by
    rw [invoice]
    simp [isNow]
  simp only [Multiset.mem_add] at gain
  rcases gain with (unchanged|free)|capture
  · exact False.elim (same (holder_unique ord was unchanged))
  · have now:=root_value _ _ free
    have paid:(y,old)∈holders p m.after + {(m.sourceName,p)} +
        released m (some m.sourceName) + priorCapture p m := by
      rw [←invoice]
      simp [was]
    simp only [Multiset.mem_add,Multiset.mem_singleton] at paid
    rcases paid with ((unchanged|removed)|child)|prior
    · exact False.elim (same (holder_unique post unchanged isNow))
    · exact False.elim (z (congrArg Prod.fst removed).symm)
    · exact .inr (.inl ⟨root_value _ _ child,now⟩)
    · exact False.elim (same ((prior_value m p prior).trans now.symm))
  · exact .inr (.inr ⟨holder_unique ord was (captured_was_root m p capture),capture⟩)

#print axioms near_owner_cases
end SplayLaminar.Packet
