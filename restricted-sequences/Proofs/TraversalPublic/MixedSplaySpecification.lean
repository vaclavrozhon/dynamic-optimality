import TraversalPublic.PreorderSpec

/-! The traversal first searches the current root. A supplied flag at its key
selects which entire child subtree to search first, recursively. -/
namespace TraversalReview
open SplayTree

def orientedPreorder {α : Type} (rightFirst : α → Bool) : BinaryTree α → List α
  | .nil => []
  | .node x l r =>
    x :: (if rightFirst x then orientedPreorder rightFirst r ++ orientedPreorder rightFirst l
      else orientedPreorder rightFirst l ++ orientedPreorder rightFirst r)

def MixedSplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α) (rightFirst : α → Bool),
    P.IsBST → Q.IsBST → SameKeys P Q →
    let w := orientedPreorder rightFirst Q
    (P.num_nodes : ℝ) ≤ splay.sequence_cost P w.get + w.length ∧
      splay.sequence_cost P w.get + w.length ≤ (C : ℝ) * P.num_nodes

end TraversalReview
