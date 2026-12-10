import AlgoLib.DataStructures.SplayTree.Complexity

/-! Root-left-right preorder and equality of key sets. This module only
imports the pinned external BST library. -/
namespace TraversalReview

def preorder {α : Type} : BinaryTree α → List α
  | .nil => []
  | .node root left right => root :: (preorder left ++ preorder right)

def SameKeys {α : Type} (P Q : BinaryTree α) : Prop :=
  ∀ x, x ∈ P ↔ x ∈ Q

end TraversalReview
