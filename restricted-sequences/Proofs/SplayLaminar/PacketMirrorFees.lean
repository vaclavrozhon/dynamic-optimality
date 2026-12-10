import SplayLaminar.PacketMirror

namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay.StaticPath SplayTraversal.Fringe SplayTraversal.Physical
open SplayTraversal.Physical.Gap Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N hi : Nat}

theorem receiver_present {T : BinaryTree Nat} {w : Fin n→Nat} (bst:T.IsBST) (i : Fin n) {y : Nat}
    (recv:y∈receiverSet T w i) : y∈T := by
  have inside {f:Nat→Bool} {fs:List (Frame Nat)} {z:Nat} (mem:z∈crossingNames f fs) :
      ∃v∈fs,v.key=z := by
    induction fs using List.twoStepInduction with
    | nil=>simp [crossingNames] at mem
    | singleton a=>simp [crossingNames] at mem
    | cons_cons a b fs ih=>
      by_cases same : f a.key=f b.key
      · have tail:z∈crossingNames f fs:=by simpa [crossingNames,same] using mem
        obtain ⟨v,vm,eq⟩:=ih tail
        exact ⟨v,by simp [vm],eq⟩
      · rcases List.mem_cons.1 (show z∈(if f a.key then a.key else b.key)::crossingNames f fs by
           simpa [crossingNames,same] using mem) with head|tail
        · split at head
          · exact ⟨a,List.mem_cons_self,head.symm⟩
          · exact ⟨b,by simp,head.symm⟩
        · obtain ⟨v,vm,eq⟩:=ih tail
          exact ⟨v,by simp [vm],eq⟩
  obtain ⟨v,vm,rfl⟩:=inside (List.mem_toFinset.1 recv)
  have member := (search_facts (w i) _ (seq_bst bst w i.castSucc)).keys v vm
  have key:=mem_iff_mem_toKeyList.1 member
  rw [seq_keys] at key
  exact mem_iff_mem_toKeyList.2 key

theorem receipt_count {T : BinaryTree Nat} {w : Fin n→Nat} (bst:T.IsBST)
    (has:∀i,w i∈T) (bound:∀y∈T,y≤N) (i : Fin n) (hits : List Nat) (bounded : ∀y∈hits,y≤N) :
    (hits.toFinset ∩ receiverSet (invT N T) (fun k=>N-w k) i).card=
      ((hits.map (N-·)).toFinset ∩ receiverSet T w i).card := by
  rw [receivers bst has bound]
  let old:=receiverSet T w i
  let used:=hits.toFinset ∩ old.image (N-·)
  have bij : used.image (N-·)=(hits.map (N-·)).toFinset ∩ old := by
    ext z
    constructor
    · intro zs
      obtain ⟨y,ym,rfl⟩:=Finset.mem_image.1 zs
      obtain ⟨on,oldmem⟩:=Finset.mem_inter.1 ym
      obtain ⟨z,zm,eq⟩:=Finset.mem_image.1 oldmem
      have zb:=bound z (receiver_present bst i zm)
      have exactz:N-y=z:=by omega
      exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_toFinset.1 on)),exactz ▸ zm⟩
    · intro zs
      obtain ⟨on,recv⟩:=Finset.mem_inter.1 zs
      obtain ⟨y,ym,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 on)
      have yn:=bounded y ym
      exact Finset.mem_image.2 ⟨y,Finset.mem_inter.2 ⟨List.mem_toFinset.2 ym,
        Finset.mem_image.2 ⟨N-y,recv,by omega⟩⟩,rfl⟩
  have inject : Set.InjOn (N-·) (↑used:Set Nat):=by
    intro x xm y ym e
    have xb:=bounded _ (List.mem_toFinset.1 (Finset.mem_inter.1 xm).1)
    have yb:=bounded _ (List.mem_toFinset.1 (Finset.mem_inter.1 ym).1)
    change N-x=N-y at e
    omega
  exact (Finset.card_image_of_injOn inject).symm.trans (congrArg Finset.card bij)

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.receipt_count
