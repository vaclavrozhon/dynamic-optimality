import TraversalPublic.PreorderSpec

/-! Sleator and Tarjan's traversal conjecture in terms of the external
library's bottom-up splay cost, with one unit per request. -/
namespace TraversalReview
open SplayTree

def SplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → SameKeys P Q →
    splay.sequence_cost P (preorder Q).get + (preorder Q).length ≤ (C : ℝ) * P.num_nodes

end TraversalReview
