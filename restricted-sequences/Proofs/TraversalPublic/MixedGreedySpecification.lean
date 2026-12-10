import TraversalPublic.GreedySpecification
import TraversalPublic.MixedSplaySpecification

/-! Count the actual points returned by the executable evaluator. Each query
node independently selects its first child. A window is run from the supplied
initial tree and requires only the keys requested in that window. -/
namespace TraversalReview

def MixedGreedyTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (P Q : BinaryTree Int) (rightFirst : Int → Bool),
    P.IsBST → Q.IsBST → SameKeys P Q →
    let cost := (Greedy.points P (orientedPreorder rightFirst Q)).length
    P.num_nodes ≤ cost ∧ cost ≤ C * P.num_nodes

def SparseMixedGreedyTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (P Q : BinaryTree Int) (rightFirst : Int → Bool),
    P.IsBST → Q.IsBST → (∀ x, x ∈ Q → x ∈ P) →
    let xs := orientedPreorder rightFirst Q
    let k := Greedy.supportSize P xs
    k ≤ (Greedy.points P xs).length ∧ (Greedy.points P xs).length ≤ C * k

def MixedGreedyWindowBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (P Q : BinaryTree Int) (rightFirst : Int → Bool) (start count : Nat),
    P.IsBST → Q.IsBST →
    let xs := ((orientedPreorder rightFirst Q).drop start).take count
    (∀ x ∈ xs, x ∈ P) →
    let k := Greedy.supportSize P xs
    k ≤ (Greedy.points P xs).length ∧ (Greedy.points P xs).length ≤ C * k

end TraversalReview
