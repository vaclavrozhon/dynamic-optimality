import SplayLaminar.SparsePublicMap

/-! Matching lower bounds for genuine successful searches, with no
restriction on order or repetitions: the initial union of search paths
is exactly the union of all subsequently visited names. -/
namespace SplayTraversal.Sparse
open SplayTraversal.Public SplayTraversal.Physical BinaryTree SplayTree SplayPath Finset
noncomputable section
variable {α:Type} [LinearOrder α]

theorem original_footprint (P:BinaryTree α) (w:List α) (bst:P.IsBST) (has:∀x∈w,x∈P) :
    footprint P w = univ.biUnion (fun i:Fin w.length=>(visited (splaySeq P w.get i.castSucc) (w.get i)).toFinset) := by
  have member (i:Fin w.length):w.get i∈P:=has _ (List.get_mem ..)
  ext y
  constructor
  · intro ym
    obtain ⟨x,xm,ym⟩:=mem_biUnion.1 ym
    obtain ⟨i,eq⟩:=List.mem_iff_get.1 (List.mem_toFinset.1 xm)
    have st:y∈visited P (w.get i):=eq ▸ List.mem_toFinset.1 ym
    obtain ⟨j,_,_,seen⟩:=(static_footprint w.get bst member 0 (Fin.last w.length) y).2
      ⟨i,Nat.zero_le _,i.isLt,st⟩
    exact mem_biUnion.2 ⟨_,mem_univ j,List.mem_toFinset.2 seen⟩
  · intro ym
    obtain ⟨i,_,hit⟩:=mem_biUnion.1 ym
    obtain ⟨j,_,_,seen⟩:=(static_footprint w.get bst member 0 (Fin.last w.length) y).1
      ⟨i,Nat.zero_le _,i.isLt,List.mem_toFinset.1 hit⟩
    exact mem_biUnion.2 ⟨w.get j,List.mem_toFinset.2 (List.get_mem ..),List.mem_toFinset.2 seen⟩

theorem footprint_le_visits (P:BinaryTree α) (w:List α) (bst:P.IsBST) (has:∀x∈w,x∈P) :
    (footprint P w).card ≤ VisitCost P w := by
  have member (i:Fin w.length):w.get i∈P:=has _ (List.get_mem ..)
  have volume:∑i:Fin w.length,(visited (splaySeq P w.get i.castSucc) (w.get i)).length = VisitCost P w:=by
    have z:=seq_cost w.get bst member
    rw [←rotation_cost_eq_sequence P w bst has] at z
    rw [visit_eq]
    exact_mod_cast z.symm
  rw [original_footprint P w bst has,←volume]
  exact card_biUnion_le.trans (sum_le_sum (fun i _=>List.toFinset_card_le _))

theorem input_cost_lower (P:BinaryTree α) (w:List α) (bst:P.IsBST) (has:∀x∈w,x∈P) :
    (footprint P w).card+w.length ≤ 2*VisitCost P w := by
  have k:=footprint_le_visits P w bst has
  have rows:w.length≤VisitCost P w:=by rw [visit_eq];omega
  omega

theorem distinct_footprint (P:BinaryTree α) (w:List α) (bst:P.IsBST) (has:∀x∈w,x∈P) (distinct:w.Nodup) :
    w.length ≤ (footprint P w).card := by
  rw [←List.toFinset_card_of_nodup distinct]
  apply card_le_card
  intro x xm
  have member:=has x (List.mem_toFinset.1 xm)
  have seen:x∈visited P x:=by
    rw [visited_native bst member]
    exact List.mem_append_right _ List.mem_cons_self
  exact mem_biUnion.2 ⟨x,xm,List.mem_toFinset.2 seen⟩


#print axioms input_cost_lower
#print axioms distinct_footprint
end
end SplayTraversal.Sparse
