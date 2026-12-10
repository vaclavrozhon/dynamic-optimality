import SplayLaminar.PacketSparsePhase
import SplayLaminar.PacketMirror

namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay.StaticPath SplayTraversal.Fringe SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

theorem row_names {T:BinaryTree Nat} {w : Fin n → Nat} (bound : ∀y∈T,y≤N) (has : ∀i,w i∈T)
    (i : Fin n) {l h : Nat} (ln : l≤N) (hn : h≤N) :
    (rowHits (invT N T) (fun i=>N-w i) i (N-h) (N-l)).map (N-·) = rowHits T w i l h := by
  simp only [rowHits,reflected_word bound has]
  exact inv_hits _ (bound _ (has i)) hn ln (state_bound bound w i.castSucc)

theorem max_packet {T : BinaryTree Nat} {w : Fin n → Nat} (bst : T.IsBST) (has : ∀i,w i∈T)
    (inj : Function.Injective w) (bound : ∀y∈T,y≤N) (l : Nat) (top : Fin (n+1) → Nat)
    (ln : l≤N) (tn : ∀i,top i≤N) (a b : Fin (n+1)) (ab:a≤b)
    (valid : ∀i∈during a b,l≤top i.castSucc)
    (active : ∀i∈during a b,w i<l → ∀y∈rowHits T w i l (top i.castSucc),InComponent w i y)
    (quiet : ∀i∈during a b,top i.castSucc<w i → rowHits T w i l (top i.castSucc)=[])
    (stable : ∀i∈during a b,(w i<l∨top i.castSucc<w i) → top i.succ=top i.castSucc)
    (own : ∀i∈during a b,l≤w i → w i≤top i.castSucc → top i.succ=w i-1∧0<w i) :
    Proper (invT N T) (fun i=>N-w i) (fun i=>N-top i) (N-l) a b := by
  have wn (i:Fin n):w i≤N:=bound _ (has i)
  have keys (i:Fin n):N-w i∈invT N T:=by
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.2 ⟨w i,List.mem_reverse.2 (mem_iff_mem_toKeyList.1 (has i)),rfl⟩
  refine ⟨inv_bst bst bound,keys,?_,ab,?_,?_,?_,?_,?_⟩
  · intro i j eq
    change N-w i=N-w j at eq
    exact inj (by have :=wn i; have :=wn j; omega)
  · intro i im
    have h:=valid i im
    exact Nat.sub_le_sub_left h N
  · intro i im beyond
    change N-w i<N-top i.castSucc at beyond
    have z:=quiet i im (by have:=wn i;have:=tn i.castSucc;omega)
    have back:=row_names bound has i ln (tn i.castSucc)
    exact List.map_eq_nil_iff.1 (back.trans z)
  · intro i im outside
    change N-w i<N-top i.castSucc ∨ N-l<N-w i at outside
    have movement:=stable i im (by have:=wn i;have:=tn i.castSucc;omega)
    exact congrArg (N-·) movement
  · intro i im lower upper
    change N-top i.castSucc≤N-w i at lower
    change N-w i≤N-l at upper
    obtain ⟨move,pos⟩:=own i im (by have:=wn i;omega) (by have:=tn i.castSucc;have:=wn i;omega)
    rw [move]
    have:=wn i
    omega
  · intro i im outside y seen
    change N-l<N-w i at outside
    have actual:=row_names bound has i ln (tn i.castSucc)
    have pre:N-y∈rowHits T w i l (top i.castSucc):=actual ▸ List.mem_map_of_mem seen
    have real:=active i im (by have:=wn i;omega) (N-y) pre
    have yN : y≤N := by
      have inT:=visited_mem ((List.mem_filter.1 seen).1)
      change y∈splaySeq (invT N T) (fun i=>N-w i) i.castSucc at inT
      rw [reflected_word bound has] at inT
      have mem:=mem_iff_mem_toKeyList.1 inT
      rw [inv_keys] at mem
      obtain ⟨v,_,rfl⟩:=List.mem_map.1 mem
      exact Nat.sub_le .. 
    have reflected:=(component wn i (Nat.sub_le N y)).2 real
    simpa [Nat.sub_sub_self yN] using reflected

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.max_packet
