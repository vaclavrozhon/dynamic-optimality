import TraversalPublic.MixedSplayBridge
import SplayLaminar.MixedLinear

namespace TraversalReview

/-- Ordinary bottom-up Splay is linear for every independently oriented
depth-first traversal of any equal-key binary search tree. -/
theorem mixed_splay_traversal : MixedSplayTraversalBound := by
  obtain ⟨C,positive,bound⟩:=SplayLaminar.Mixed.Execution.linear
  exact mixed_splay_from_native positive bound

end TraversalReview
#print axioms TraversalReview.mixed_splay_traversal
