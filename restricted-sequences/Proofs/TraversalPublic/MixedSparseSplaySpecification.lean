import TraversalPublic.MixedSplaySpecification
import TraversalPublic.SparseSplaySpecification

/-! The independent tree Q may omit any keys. The initial static search
paths to the issued keys determine the pruned size k. -/
namespace TraversalReview
open SplayTree

def MixedSparseSplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α) (f : α → Bool),
    P.IsBST → Q.IsBST → (∀ x ∈ Q, x ∈ P) →
    let w := orientedPreorder f Q
    let k := prunedSize P w
    (k : ℝ) ≤ splay.sequence_cost P w.get + w.length ∧
      splay.sequence_cost P w.get + w.length ≤ (C : ℝ) * k

end TraversalReview
