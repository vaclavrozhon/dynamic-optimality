import TraversalPublic.MixedSparseSplayBridge
import SplayLaminar.MixedPartialLinear

namespace TraversalReview

theorem mixed_sparse_splay_traversal : MixedSparseSplayTraversalBound := by
  obtain ⟨C,positive,bound⟩ := SplayLaminar.Mixed.PartialExecution.linear
  exact mixed_sparse_splay_from_native positive bound

end TraversalReview
#print axioms TraversalReview.mixed_sparse_splay_traversal
