import SplayLaminar.PacketExterior
import SplayLaminar.CappedSpan

/-! Concrete one-step extraction at each original proper-phase Splay
search, retaining all original pairs as well as exact far contacts. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (visited)
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def farVisits : SweepRow hi l l' t u → List Nat
  | .far _ m=>contacts m
  | _=>[]

theorem reset_le_visits (r : SweepRow hi l l' t u) (ord : t.Ordered) (f : Nat→Nat) (mono : Monotone f) :
    r.chargedFar f≤(colors f r.farVisits).card := by
  cases r with
  | idle=>simp [chargedFar]
  | own=>simp [chargedFar]
  | far m=>exact reset_color_count f mono m ord none

structure Original (r : SweepRow hi l l' t u) (T : BinaryTree Nat) (x : Nat) (active : Prop) : Prop where
  source : r.source= (if active ∧ l≤x ∧ x≤hi then some x else none)
  farVisits : r.farVisits= (if active ∧ hi<x then hitsIn l hi T x else [])
  pair : ∀y q,r.nativeMates y q→Mates (descend T x).2 y q
  data : ∀m,r.ownMatch=some m →
      m.sourceName=x ∧ ownTape m=frameTape (x+1) hi (descend T x).2

/-- The upper and lower endpoint are named physical ranks, but neither
has to be present in the original dictionary. The pivot is present. -/
theorem from_query {x lo hi next : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (has : x∈T)
    (range : lo≤hi) (outside : (x<lo∨hi<x)→next=lo)
    (inside : lo≤x→x≤hi→next=x+1) (quiet : x<lo→hitsIn lo hi T x=[]) :
    ∃r:SweepRow hi lo next (clip lo hi T) (clip next hi (splay T x)),r.Original T x True := by
  classical
  rcases lt_or_ge x lo with low|lower
  · have endEq:=outside (.inl low)
    subst next
    have same:=Arm.quiet_shape T bst has (.inl low) range (quiet low)
    have row:(SweepRow.idle lo (clip lo hi T) : SweepRow hi lo lo _ _).Original T x True:=by
      constructor
      · simp [source,ownMatch,low.not_ge]
      · simp [farVisits,show ¬hi<x by omega]
      · simp [nativeMates]
      · simp [ownMatch]
    rw [←same]
    exact ⟨_,row⟩
  · rcases lt_or_ge hi x with high|upper
    · have endEq:=outside (.inr high)
      subst next
      obtain ⟨m,pre,post,_,names⟩:=genuine_tape_right T bst has high range
      have row:(SweepRow.far lo m : SweepRow hi lo lo _ _).Original T x True:=by
        constructor
        · simp [source,ownMatch,high.not_ge]
        · simp [farVisits,high,names]
        · simp [nativeMates]
        · simp [ownMatch]
      rw [←pre,←post]
      exact ⟨_,row⟩
    · obtain rfl:=inside lower upper
      obtain ⟨m,pre,post,src,tape⟩:=actual_own_tape T bst has upper
      let r:=SweepRow.own lo x T m bst has lower upper src pre tape
      have row:r.Original T x True:=by
        constructor
        · simp [r,source,ownMatch,src,lower,upper]
        · simp [r,farVisits,upper.not_gt]
        · exact fun _ _ h=>h
        · intro q qm
          have same:m=q:=Option.some.inj qm
          exact same ▸ ⟨src,tape⟩
      rw [←post]
      exact ⟨r,row⟩

end SweepRow
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.SweepRow.from_query
