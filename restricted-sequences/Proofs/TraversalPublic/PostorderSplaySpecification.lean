import TraversalPublic.PreorderSpec

namespace TraversalReview
open SplayTree

def postorder {α : Type} : BinaryTree α → List α
  | .nil => []
  | .node x l r => postorder l ++ postorder r ++ [x]

def PostorderSplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → SameKeys P Q →
    let w := postorder Q
    (P.num_nodes : ℝ) ≤ splay.sequence_cost P w.get + w.length ∧
      splay.sequence_cost P w.get + w.length ≤ (C : ℝ) * P.num_nodes

end TraversalReview
