import TraversalPublic.PostorderSplaySpecification
import TraversalPublic.SparseSplaySpecification

namespace TraversalReview
open SplayTree

/-- The requested postorder tree may use any subset of the initial dictionary. -/
def SparsePostorderSplayTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → (∀x∈Q,x∈P) →
    let w:=postorder Q
    let k:=prunedSize P w
    (k : ℝ) ≤ splay.sequence_cost P w.get+w.length ∧
      splay.sequence_cost P w.get+w.length ≤ (C : ℝ)*k

end TraversalReview
