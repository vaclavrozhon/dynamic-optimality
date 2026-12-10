import TraversalPublic.PreorderSpec

/-! A static size for a partial traversal. Recursively discard any
dictionary subtree to which no request is routed. Count each remaining
original dictionary node once. This includes connector nodes between the
root and requested keys. The root traversal cost is the external library's
rotation count plus one unit per request. -/
namespace TraversalReview
open SplayTree

def prunedSize {α : Type} [LinearOrder α] : BinaryTree α → List α → Nat
  | .nil, _ => 0
  | .node root left right, targets =>
    if targets.isEmpty then 0 else
      1 + prunedSize left (targets.filter (fun x => x < root))
        + prunedSize right (targets.filter (fun x => root < x))

def SparseSplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → (∀ x ∈ Q, x ∈ P) →
    let w := preorder Q
    let k := prunedSize P w
    (k : ℝ) ≤ splay.sequence_cost P w.get + w.length ∧
      splay.sequence_cost P w.get + w.length ≤ (C : ℝ) * k

end TraversalReview
