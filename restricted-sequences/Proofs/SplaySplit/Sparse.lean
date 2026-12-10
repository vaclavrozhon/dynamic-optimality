import SplaySplit.PruneWord
import SplaySplit.PublicRank
import TraversalPublic.SparseSplayCheck

/-! Sparse ordinary split words cost only their initial search hull.
The whole-subtree pruning simulation preserves every actual search
length and split child. The constant is the same as in the dense theorem,
with no new charge for unqueried parts of the original dictionary. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable {α : Type} [LinearOrder α]

theorem footprint_keeps (P : BinaryTree α) (bst : P.IsBST) (word : List α)
    (present : ∀ x ∈ word, x ∈ P) : ∀ x ∈ word,
      x ∈ prune (fun y => decide (y ∈ SplayTraversal.Sparse.footprint P word)) P := by
  intro x requested
  let p := fun y => decide (y ∈ SplayTraversal.Sparse.footprint P word)
  have good : ∀ y ∈ SplayTraversal.Physical.visited P x, p y = true := by
    intro y hit
    apply decide_eq_true
    exact mem_biUnion.2 ⟨x, List.mem_toFinset.2 requested, List.mem_toFinset.2 hit⟩
  have source : x ∈ SplayTraversal.Physical.visited P x := by
    rw [visited_native bst (present x requested)]
    exact List.mem_append_right _ (.head _)
  exact visited_mem ((prune_visited p good).symm ▸ source)

theorem footprint_tree_size (P : BinaryTree α) (bst : P.IsBST) (word : List α) :
    (prune (fun y => decide (y ∈ SplayTraversal.Sparse.footprint P word)) P).num_nodes ≤
      TraversalReview.prunedSize P word := by
  let p := fun y => decide (y ∈ SplayTraversal.Sparse.footprint P word)
  have unique := ((IsBST_iff_toKeyList_sorted _).1 (prune_bst p P bst)).nodup
  rw [TraversalReview.pruned_size_agrees P bst word, num_nodes_eq_length_toKeyList,
    ←List.toFinset_card_of_nodup unique]
  apply card_le_card
  intro y member
  exact of_decide_eq_true ((List.mem_filter.1
    ((prune_keys p P).subset (List.mem_toFinset.1 member))).2)

end
end SplaySplit

namespace TraversalReview
open BinaryTree SplayTree SplayOrdinary
noncomputable section

theorem sparse_splay_split : SparseSplaySplitBound := by
  obtain ⟨C, positive, dense⟩ := splay_split
  refine ⟨C, positive, ?_⟩
  intro α inst P bst word a run
  let p := fun y => decide (y ∈ SplayTraversal.Sparse.footprint P word)
  have keeps := SplaySplit.footprint_keeps P bst word run.initial_present
  have ordered : ∀ U ∈ [P], U.IsBST := by
    intro U member
    obtain rfl := List.mem_singleton.1 member
    exact bst
  have covered : ∀ U ∈ [P], ∀ x ∈ word, x ∈ U → x ∈ prune p U := by
    intro U member x requested _
    obtain rfl := List.mem_singleton.1 member
    exact keeps x requested
  have thin := run.pruned p ordered covered
  have plain : OrdinarySplitRun [prune p P] word.length a := by
    simpa only [List.map_cons, List.map_nil] using thin.erase
  exact (dense (prune p P) (prune_bst p P bst) plain).trans
    (Nat.mul_le_mul_left C (SplaySplit.footprint_tree_size P bst word))

end
end TraversalReview
#print axioms SplaySplit.footprint_keeps
#print axioms TraversalReview.sparse_splay_split
