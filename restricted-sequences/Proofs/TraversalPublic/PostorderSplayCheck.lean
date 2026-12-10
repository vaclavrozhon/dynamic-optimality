import TraversalPublic.PostorderSplayBridge
import SplayTraversal.PostorderLinear

namespace TraversalReview

theorem postorder_splay_traversal : PostorderSplayTraversalBound := by
  obtain ⟨C,positive,native⟩:=SplayTraversal.Physical.Postorder.rank_linear
  exact postorder_splay_from_native (C:=C) positive native

end TraversalReview
#print axioms TraversalReview.postorder_splay_traversal
