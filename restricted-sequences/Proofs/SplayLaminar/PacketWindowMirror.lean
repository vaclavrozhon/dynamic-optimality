import SplayLaminar.PacketSiteFees
import SplayLaminar.PacketSparseTail

/-! Preserve the entire invoice, including the temporal and spatial
identity of the receiver when the maximum-query arm is reflected. -/
namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay.StaticPath SplayTraversal.Fringe SplayTraversal.Physical
open SplayTraversal.Physical.Gap Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n N : Nat} {T:BinaryTree Nat} {w:Fin n→Nat}

theorem row_receipts (bst:T.IsBST) (has:∀i,w i∈T) (bound:∀y∈T,y≤N) (i:Fin n) {l h : Nat} (ln:l≤N) (hn:h≤N) :
    ((rowHits (invT N T) (fun j=>N-w j) i (N-h) (N-l)).toFinset ∩receiverSet (invT N T) (fun j=>N-w j) i).card=
    ((rowHits T w i l h).toFinset∩receiverSet T w i).card := by
  let ys:=rowHits (invT N T) (fun j=>N-w j) i (N-h) (N-l)
  have cap (y : Nat) (ym:y∈ys):y≤N:=by
    have key:=visited_mem ((List.mem_filter.1 ym).1)
    change y∈splaySeq (invT N T) (fun j=>N-w j) i.castSucc at key
    rw [reflected_word bound has] at key
    have mem:=mem_iff_mem_toKeyList.1 key
    rw [inv_keys] at mem
    obtain ⟨v,_,rfl⟩:=List.mem_map.1 mem
    exact Nat.sub_le ..
  have native:ys.map (N-·)=rowHits T w i l h:=row_names bound has i ln hn
  exact (receipt_count bst has bound i ys cap).trans (by rw [native])

theorem all_own_far_receipts (bst:T.IsBST) (has:∀i,w i∈T) (bound:∀y∈T,y≤N)
    {l : Nat} {top : Fin (n+1)→Nat} (ln:l≤N) (tn:∀i,top i≤N) {a b:Fin (n+1)}
    (P : Proper (invT N T) (fun i=>N-w i) (fun t=>N-top t) (N-l) a b) (H:Sweep n (N-l))
    (cuts:∀i,H.cut i=N-top (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq (invT N T) (fun j=>N-w j) i.castSucc) (N-w i) (i∈during a b)) :
    H.nearFees (invT N T) (fun j=>N-w j)+H.farFees (invT N T) (fun j=>N-w j) ≤
      ∑i∈during a b,((rowHits T w i l (top i.castSucc)).toFinset∩receiverSet T w i).card := by
  exact (H.native_receipt_budget P cuts real).trans_eq
    (Finset.sum_congr rfl (fun i _=>row_receipts bst has bound i ln (tn i.castSucc)))

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.all_own_far_receipts
