import SplayLaminar.PacketPendingFibers

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

/-- All source and effective FAR names are prepaid, with a cut at each one. -/
def exceptions (f : Nat→Nat) : Finset Nat :=
  univ.biUnion (fun i=>(H.step i).resetsAt f) ∪ univ.biUnion (fun i=>(H.step i).source.toFinset)

theorem exceptions_size (f : Nat→Nat) :
    (H.exceptions f).card ≤ ∑i,((H.step i).resetsAt f).card+∑i,(H.step i).paidOwn := by
  have resets := card_biUnion_le (s:=univ) (t:=fun i:Fin n=>(H.step i).resetsAt f)
  have src := card_biUnion_le (s:=univ) (t:=fun i:Fin n=>(H.step i).source.toFinset)
  have row {h l l' u v} (r:SweepRow h l l' u v) : r.source.toFinset.card≤r.paidOwn := by
    cases r <;> simp [SweepRow.source,SweepRow.ownMatch,SweepRow.paidOwn]
  exact (card_union_le ..).trans (Nat.add_le_add resets (src.trans (sum_le_sum fun i _=>row (H.step i))))

/-- Logarithmic startup for first different-color genuine near matches
in an actual one-sided Splay phase, including names selected arbitrarily
late. The budget counts arbitrary-size physical blocks only via colors. -/
theorem selection_log {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (K : Nat) :
    (K+1)*(H.selected f).card ≤ (K+1)*((H.exceptions f).card+
      2*((2*(palette (H.state 0) f).card+(H.exceptions f).card+2)*(5+3*(K.log2+1))+
         3*∑i,(H.step i).paidOwn)+2*H.nearFees T w)+2*∑i,(H.step i).roots.card := by
  let Z:=H.exceptions f
  let Y:=H.quietCrosses f \ Z
  have selected : H.selected f=Y∪Z := by
    change (H.quietCrosses f ∪ _)∪_= (H.quietCrosses f \ (_ ∪ _))∪(_ ∪ _)
    ext y
    simp only [mem_union,mem_sdiff]
    tauto
  have cap : (H.selected f).card ≤ Y.card+Z.card := selected ▸ card_union_le ..
  by_cases empty:Y=∅
  · rw [empty,card_empty,zero_add] at cap
    have h := Nat.mul_le_mul_left (K+1) cap
    change (K+1)*(H.selected f).card ≤ (K+1)*(Z.card+_+_)+_
    apply le_trans h
    exact (Nat.mul_le_mul_left (K+1) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans (Nat.le_add_right ..)
  obtain ⟨sample,sm⟩ := nonempty_iff_ne_empty.2 empty
  have dated : ∀y∈Y,∃i,H.First f y i := fun y ym=>H.quiet_has_first (mem_sdiff.1 ym).1
  let date := fun y=>if yes:y∈Y then Classical.choose (dated y yes) else Classical.choose (dated sample sm)
  have first (y) (ym:y∈Y) : H.First f y (date y) := by
    simpa [date,ym] using Classical.choose_spec (dated y ym)
  have protected_ : H.Protected Z Y date f := {
    clear:=fun _ ym=>(mem_sdiff.1 ym).2
    first:=first
    reset:=fun i _ ym=>mem_union_left _ (mem_biUnion.2 ⟨i,mem_univ _,ym⟩)
    source:=fun i y src=>mem_union_right _ (mem_biUnion.2 ⟨i,mem_univ _,by simp [src]⟩) }
  have init : Y⊆externalNames (H.state 0) f := fun y ym=>(first y ym).external H mono one
  have amount := protected_packets H.init mono init Z
  change (Y.image (H.fineOrigin f Z)).card≤2*(palette (H.state 0) f).card+Z.card+2 at amount
  have own := H.pending_single_colors P cuts real active f mono one Z (H.entrants f Z)
    (fun i=>Finset.filter_subset ..)
    (fun i y ym j _ h=>(mem_filter.1 ym).2.1 (protected_.reset j h))
    (fun i y ym=>(mem_filter.1 ym).2.2)
  have global := protected_.total mono one K
  have entry := Nat.mul_le_mul_right (3+3*(K.log2+1)) amount
  have step := Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (K+1) (Nat.add_le_add entry own)) (∑i,(H.step i).roots.card))
  have bound := global.trans step
  have full := Nat.mul_le_mul_left (K+1) cap
  change (K+1)*(H.selected f).card ≤ (K+1)*(Z.card+_+_)+_
  nlinarith only [full,bound]

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.selection_log
