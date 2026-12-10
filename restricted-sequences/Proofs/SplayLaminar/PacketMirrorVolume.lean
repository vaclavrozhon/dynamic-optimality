import SplayLaminar.PacketMirrorFees
import SplayLaminar.PacketLeftInput

namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay.StaticPath SplayTraversal.Fringe SplayTraversal.Physical
open SplayTraversal.Physical.Gap Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

theorem mirrored_fees {T : BinaryTree Nat} {w : Fin n→Nat} (bst:T.IsBST)
    (has:∀i,w i∈T) (bound:∀y∈T,y≤N) {a b : Fin (n+1)} {l : Nat} (top : Fin (n+1)→Nat)
    (ln:l≤N) (tn:∀i,top i≤N) (ab:a≤b) (H:Sweep n (N-l))
    (cuts:∀i,H.cut i=N-top (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq (invT N T) (fun j=>N-w j) i.castSucc) (N-w i) (i∈during a b)) :
    H.farFees (invT N T) (fun j=>N-w j) =
      ∑i,if i∈during a b ∧ w i<l then ((rowHits T w i l (top i.castSucc)).toFinset∩receiverSet T w i).card else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  have wi:=bound _ (has i)
  have side:(N-l<N-w i)↔w i<l:=by omega
  have visits:=(real i).farVisits
  by_cases yes:i∈during a b ∧ w i<l
  · have floor: H.cut i.castSucc=N-top i.castSucc := (cuts _).trans (congrArg (fun s=>N-top s) ((phase_ends ab i).1 yes.1).1)
    have names:(H.step i).farVisits=rowHits (invT N T) (fun j=>N-w j) i (N-top i.castSucc) (N-l):=by
      conv at visits => rhs;rw [floor]
      have both:i∈during a b ∧ N-l<N-w i:=⟨yes.1,side.2 yes.2⟩
      simpa only [ite_eq_left both,rowHits] using visits
    have native:=row_names bound has i ln (tn i.castSucc)
    have cap (y : Nat) (ym:y∈(H.step i).farVisits):y≤N:=by
      rw [names] at ym
      have hit:=visited_mem ((List.mem_filter.1 ym).1)
      change y∈splaySeq (invT N T) (fun i=>N-w i) i.castSucc at hit
      rw [reflected_word bound has] at hit
      have key:=mem_iff_mem_toKeyList.1 hit
      rw [inv_keys] at key
      obtain ⟨v,_,rfl⟩:=List.mem_map.1 key
      exact Nat.sub_le ..
    rw [receipt_count bst has bound i _ cap,names,native,ite_eq_left yes]
  · have none:(H.step i).farVisits=[]:=by
      rw [visits,ite_eq_right]
      simpa only [side] using yes
    rw [ite_eq_right yes,none]
    simp

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.mirrored_fees
