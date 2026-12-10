import SplaySplit.Sparse
import SplaySplit.VisitRun
import TraversalPublic.SparseSplitSpecification

/-! The initial search hull is also a lower bound for actual split work.
Its lower proof uses exact pruning and visited names, without the dense
linear theorem. Combining it with the sparse upper theorem gives a
two-sided bound for every prefix and component interleaving. -/
namespace TraversalReview
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section

theorem split_initial_hull_lower {α : Type} [LinearOrder α]
    {T : BinaryTree α} (bst : T.IsBST) {word : List α} {a : Nat}
    (run : OrdinarySplitWord [T] word a) : prunedSize T word ≤ a + word.length := by
  obtain ⟨seen, recorded⟩ := run.record_visits
  have ordered : ∀ U ∈ [T], U.IsBST := by
    intro U member
    obtain rfl := List.mem_singleton.1 member
    exact bst
  rw [pruned_size_agrees T bst word]
  exact (card_le_card (recorded.initial_hull_subset bst)).trans (recorded.card_le_cost ordered)

theorem sparse_split : SparseSplitBound := by
  obtain ⟨C, positive, upper⟩ := sparse_splay_split
  refine ⟨C, positive, ?_⟩
  intro α inst T bst word a run
  exact ⟨split_initial_hull_lower bst run, upper T bst word run⟩

end
end TraversalReview
#print axioms TraversalReview.split_initial_hull_lower
#print axioms TraversalReview.sparse_split
