import SplayTraversal.PostorderBatchPrice
import SplayTraversal.PostorderEnvelopeSum
import SplayTraversal.PostorderRecordPrice

/-! A complete 312-avoiding rank word has linear ordinary bottom-up Splay
visit cost from every initial BST on its dictionary. The cost includes the
successful request itself on each date. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section

theorem dictionary_caps {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat)
    (rank:∀y∈T,y<n) :
    (Mixed.names T w).card≤n ∧ (SplayTraversal.Sparse.footprint T (List.ofFn w)).card≤n := by
  have actual : Mixed.names T w ⊆ range n := by
    intro y ym
    obtain ⟨i,_,atI⟩:=mem_biUnion.1 ym
    have present:y∈splaySeq T w i.castSucc:=visited_mem (List.mem_toFinset.1 atI)
    rw [mem_iff_mem_toKeyList,seq_keys] at present
    exact mem_range.2 (rank y (mem_iff_mem_toKeyList.2 present))
  have initial : SplayTraversal.Sparse.footprint T (List.ofFn w) ⊆ range n := by
    intro y ym
    obtain ⟨x,_,atX⟩:=mem_biUnion.1 ym
    exact mem_range.2 (rank y (visited_mem (List.mem_toFinset.1 atX)))
  simpa using And.intro (card_le_card actual) (card_le_card initial)

theorem lower_partition {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) (S:Schedule w) :
    (∑i,(lower T w i).card) ≤ (∑i,(oldLower T w S i).card) + ∑i,(insideLower T w S i).card := by
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have covered : lower T w i ⊆ oldLower T w S i ∪ insideLower T w S i := by
    intro y ym
    by_cases less:y<low w (S.batch i)
    · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 ym).1,less⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨ym,Nat.le_of_not_gt less⟩)
  exact (card_le_card covered).trans (card_union_le ..)

theorem rank_linear : ∃C:Nat,0<C ∧ ∀{n:Nat}(T:BinaryTree Nat)(w:Fin n→Nat),
    T.IsBST → (∀i,w i∈T) → (∀y∈T,y<n) → Schedule w →
    (∑i,(Mixed.path T w i).length)≤C*n := by
  obtain ⟨A,interior⟩:=inside_lower_sum
  obtain ⟨D,record⟩:=SplayTraversal.Physical.Record.envelope_linear
  refine ⟨18+18*A+D,by omega,?_⟩
  intro n T w bst has rank S
  obtain ⟨names,foot⟩:=dictionary_caps T w rank
  have old8 : (∑i,(oldLower T w S i).card)≤8*n := by
    have bill:=old_lower_sum S bst has
    omega
  have recent : (∑i,(insideLower T w S i).card)≤A*(9*n) :=
    (interior T w S bst has).trans (Nat.mul_le_mul_left _ (by omega))
  have lowTotal := (lower_partition T w S).trans (Nat.add_le_add old8 recent)
  have allNamed : ∀x∈List.ofFn w,x∈T := by
    intro x xm
    obtain ⟨i,rfl⟩:=List.mem_ofFn.1 xm
    exact has i
  have upper := (exposed_envelope T w).trans ((record T (List.ofFn w) bst allNamed).trans
    (Nat.mul_le_mul_left D foot))
  have all:=visit_reduction T w bst has S.avoids S.injective
  calc
    _ ≤ _ := all
    _ ≤ n+2*(8*n+A*(9*n))+D*n+n := by omega
    _ = _ := by ring

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.rank_linear
