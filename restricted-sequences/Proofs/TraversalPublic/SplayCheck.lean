import TraversalPublic.SplaySpecification
import SplayLaminar.TraversalLinearPublic

namespace TraversalReview
open BinaryTree SplayTree

private theorem preorder_agrees {α : Type} (Q : BinaryTree α) :
    preorder Q = SplayPath.preorder Q := by
  induction Q with
  | nil => rfl
  | node key left right il ir => simp [preorder, SplayPath.preorder, il, ir]

theorem splay_traversal : SplayTraversalBound := by
  obtain ⟨C, positive, bound⟩ := SplayTraversal.Public.ordinary_preorder_time_linear
  refine ⟨C, positive, ?_⟩
  intro α inst P Q pb qb same
  have orderP := (IsBST_iff_toKeyList_sorted P).mp pb
  have orderQ := (IsBST_iff_toKeyList_sorted Q).mp qb
  have keys : P.toKeyList = Q.toKeyList :=
    orderP.eq_of_mem_iff orderQ (fun x => by simpa only [←mem_iff_mem_toKeyList] using same x)
  have size : (SplayPath.preorder Q).length = P.num_nodes := by
    rw [num_nodes_eq_length_toKeyList, keys]
    exact (SplayPath.preorder_perm Q).length_eq
  rw [preorder_agrees]
  have price := bound P Q pb qb keys
  rw [Nat.cast_mul] at price
  have length_cast : ((SplayPath.preorder Q).length : ℝ) = (P.num_nodes : ℝ) := by
    exact_mod_cast size
  rw [length_cast]
  exact price

end TraversalReview

#print axioms TraversalReview.splay_traversal
