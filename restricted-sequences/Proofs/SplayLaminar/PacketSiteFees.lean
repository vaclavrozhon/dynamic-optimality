import SplayLaminar.PacketOwnFees
import SplayLaminar.PacketMirrorVolume

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open SplayTraversal.Fringe Finset SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n hi : Nat}

namespace SweepRow
variable {l l' : Nat} {t u : Tree}

theorem receipt_row {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {active : Prop}
    (h : r.Original T x active) (bst:T.IsBST) (has:x∈T) (R:Finset Nat) :
    (r.contactsAt∩R).card+(r.farVisits.toFinset∩R).card ≤ if active then ((hitsIn l hi T x).toFinset∩R).card else 0 := by
  have visits:=h.farVisits
  cases q:r.ownMatch with
  | none=>
    have nil:r.contactsAt=∅:=by cases r <;> simp_all [ownMatch,contactsAt]
    by_cases ac:active <;> by_cases far:hi<x <;> simp [visits,nil,ac,far]
  | some m=>
    have src:r.source=some x:=by simp [SweepRow.source,q,(h.data m q).1]
    obtain ⟨_,ac,lower,upper⟩:=original_source h src
    have zero:r.farVisits=[]:=by simpa [upper.not_gt] using visits
    rw [original_contacts h q bst has,zero,ite_eq_left ac]
    simp only [List.toFinset_nil,Finset.empty_inter,Finset.card_empty,Nat.add_zero]
    apply Finset.card_le_card
    intro y ym
    obtain ⟨hit,rec⟩:=Finset.mem_inter.1 ym
    obtain ⟨raw,range⟩:=List.mem_filter.1 (List.mem_toFinset.1 hit)
    simp [inRange] at range
    exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_filter.2 ⟨raw,by simp [inRange];omega⟩),rec⟩
end SweepRow

theorem Sweep.native_receipt_budget {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat}
    {w : Fin n→Nat} (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b)) :
    H.nearFees T w + H.farFees T w ≤
      ∑i∈during a b,((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card := by
  let bills:=fun i=>((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card
  have one (i:Fin n) : ((H.step i).contactsAt∩Gap.receiverSet T w i).card+
      ((H.step i).farVisits.toFinset∩Gap.receiverSet T w i).card ≤ if i∈during a b then bills i else 0 := by
    have used:=SweepRow.receipt_row (real i) (seq_bst P.bst w _) (seq_member (P.has i) w _) (Gap.receiverSet T w i)
    by_cases im:i∈during a b
    · have eq: H.cut i.castSucc=lo i.castSucc := (cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
      simpa only [ite_eq_left im,eq,rowHits,bills] using used
    · simpa only [ite_eq_right im] using used
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at all
  simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter,bills,Sweep.nearFees,Sweep.farFees] using all

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.native_receipt_budget
