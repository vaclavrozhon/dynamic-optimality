import TraversalPublic.SplitWordSpecification

/-! Tight sparse split cost, stated with the initial dictionary and the
prescribed chronological request word only. The size prunedSize counts
the initial union of search paths, without proof-internal histories. -/
namespace TraversalReview
open BinaryTree SplayTree

def SparseSplitBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (T : BinaryTree α),
    T.IsBST → ∀ (word : List α) {rotations : Nat}, OrdinarySplitWord [T] word rotations →
      let k := prunedSize T word
      k ≤ rotations + word.length ∧ rotations + word.length ≤ C * k

end TraversalReview
