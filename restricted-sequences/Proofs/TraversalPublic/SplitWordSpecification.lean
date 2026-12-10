import TraversalPublic.SplitSpecification
import TraversalPublic.SparseSplaySpecification

/-! The ordinary split process with its prescribed chronological word.
The initial footprint size is the independently defined prunedSize: it
counts every initial root-to-request path vertex once, including connector
keys that are never requested. No proof-internal row or palette is used. -/
namespace TraversalReview
open BinaryTree SplayTree

inductive OrdinarySplitWord {α : Type} [LinearOrder α] :
    List (BinaryTree α) → List α → Nat → Prop where
  | stop (forest : List (BinaryTree α)) : OrdinarySplitWord forest [] 0
  | split {forest rest : List (BinaryTree α)} {T l r : BinaryTree α}
      {x : α} {word : List α} {rotations : Nat}
      (choose : forest.Perm (T :: rest)) (present : x ∈ T)
      (result : splay T x = .node x l r)
      (next : OrdinarySplitWord (l :: r :: rest) word rotations) :
      OrdinarySplitWord forest (x :: word) ((descend T x).2.length + rotations)

def SparseSplaySplitBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (T : BinaryTree α),
    T.IsBST → ∀ (word : List α) {rotations : Nat}, OrdinarySplitWord [T] word rotations →
      rotations + word.length ≤ C * prunedSize T word

end TraversalReview
