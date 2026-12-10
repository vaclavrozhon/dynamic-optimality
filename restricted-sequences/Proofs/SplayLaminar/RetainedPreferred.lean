import SplayLaminar.RetainedCut
import SplayLaminar.RetainedStrahlerCount

/-! Matching the left-to-right frontier of original inputs with the genuine
off-path pieces in the retained tree's Strahler decomposition. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayTraversal.Public (occupied)
noncomputable section

theorem Top.ordered {T U:Tree} (top:Top U T) (bst:T.IsBST) : U.IsBST := by
  have order:(U.toKeyList).Sublist (T.toKeyList):=by
    induction top with
    | empty=>simp [BinaryTree.toKeyList]
    | @grow k a b l r _ _ il ir=>
      simpa [BinaryTree.toKeyList,List.append_assoc] using (il (IsBST_left_of_IsBST bst)).append ((ir (IsBST_right_of_IsBST bst)).cons_cons k)
  exact (IsBST_iff_toKeyList_sorted _).2 (((IsBST_iff_toKeyList_sorted _).1 bst).sublist order)

theorem off_shape (l a:Tree) : (blocks l a .nil).map Prod.snd=offChild a := by
  cases a <;> simp [blocks,offChild,occupied]

theorem preferred_frontier {T U:Tree} (old:Top U T) :
    ((blocks T U (preferred U)).map Prod.snd).Perm (branches U) := by
  induction old with
  | empty=>simp [blocks,preferred,branches]
  | @grow p a b l r hl hr il ir=>
    simp only [preferred,branches]
    by_cases pick:rankS b ≤ rankS a
    · simp only [if_pos pick,blocks,List.map_append,off_shape]
      exact (il.append_right _).trans (List.perm_append_comm)
    · simp only [if_neg pick,blocks,List.map_append,off_shape]
      exact ir.append_left _

theorem preferred_charge {T U:Tree} (old:Top U T) (bst:T.IsBST) :
    (forksOf U).card+((blocks T U (preferred U)).map (fun B=>(forksOf B.2).card*rankS B.2)).sum ≤
      (forksOf U).card*rankS U := by
  have perm:= (preferred_frontier old).map (fun B=>(forksOf B).card*rankS B)
  have eq:=perm.sum_eq
  simp only [List.map_map,Function.comp_def] at eq
  rw [eq]
  exact charge U (old.ordered bst)

theorem preferred_rank {T U:Tree} (old:Top U T) {B:Tree×Tree} (bm:B∈blocks T U (preferred U)) :
    rankS B.2 < rankS U := branches_rank ((preferred_frontier old).mem_iff.1 (List.mem_map.2 ⟨B,bm,rfl⟩))

theorem preferred_positive {U:Tree} (nonempty:U≠.nil) : 1≤(keys (preferred U)).card := by
  cases U with
  | nil=>exact (nonempty rfl).elim
  | node x l r=>
    apply card_pos.2
    refine ⟨x,keys_mem.2 ?_⟩
    unfold preferred
    split <;> exact .here
#print axioms preferred_charge
end
end SplayLaminar.Preorder.Retained
