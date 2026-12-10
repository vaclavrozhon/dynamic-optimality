import SplayLaminar.TraversalLinear
import SplayLaminar.TraversalLinearBridge

/-! Ordinary bottom-up splay traverses the preorder of any prescribed BST
in linear time from any BST containing the same keys. The one coefficient
works for all key orders, both input trees, and the empty dictionary. -/
namespace SplayTraversal.Public
open BinaryTree SplayTree SplayPath SplayLaminar.Preorder.Retained.Geometric
noncomputable section

theorem ordinary_preorder_visits_at_coefficient {α:Type} [LinearOrder α]
    (P Q:BinaryTree α) (pb:P.IsBST) (qb:Q.IsBST) (same:P.toKeyList=Q.toKeyList) :
    VisitCost P (preorder Q) ≤ traversalCoefficient*P.num_nodes :=
  visits_from_linear_rows ordinary_at_coefficient P Q pb qb same

theorem ordinary_preorder_traversal_linear : ∃C:Nat,0<C ∧ ∀{α:Type}[LinearOrder α] (P Q:BinaryTree α),
    P.IsBST → Q.IsBST → P.toKeyList=Q.toKeyList → VisitCost P (preorder Q) ≤ C*P.num_nodes :=
  ⟨traversalCoefficient,coefficient_pos,ordinary_preorder_visits_at_coefficient⟩

theorem ordinary_preorder_time_linear : ∃C:Nat,0<C ∧ ∀{α:Type}[LinearOrder α] (P Q:BinaryTree α),
    P.IsBST → Q.IsBST → P.toKeyList=Q.toKeyList →
    splay.sequence_cost P (preorder Q).get + P.num_nodes ≤ (C*P.num_nodes:Nat) :=
  ⟨traversalCoefficient,coefficient_pos,sequence_from_linear_rows ordinary_at_coefficient⟩

theorem ordinary_preorder_rotations_linear : ∃C:Nat,0<C ∧ ∀{α:Type}[LinearOrder α] (P Q:BinaryTree α),
    P.IsBST → Q.IsBST → P.toKeyList=Q.toKeyList → RotationCost P (preorder Q) ≤ C*P.num_nodes := by
  refine ⟨traversalCoefficient,coefficient_pos,?_⟩
  intro α inst P Q pb qb same
  exact (preorder_rotations_eq_visits_sub P Q same).le.trans
    ((Nat.sub_le _ _).trans (ordinary_preorder_visits_at_coefficient P Q pb qb same))

end
end SplayTraversal.Public

namespace SplayTraversal.Pattern
open BinaryTree SplayTree SplayPath SplayTraversal.Public SplayLaminar.Preorder.Retained.Geometric
noncomputable section

theorem avoiding_permutation_linear : ∃C:Nat,0<C ∧ ∀{α:Type}[LinearOrder α] (P:BinaryTree α) (w:List α),
    P.IsBST → w.Perm P.toKeyList → Avoids w →
    VisitCost P w ≤ C*w.length ∧ splay.sequence_cost P w.get+w.length ≤ (C*w.length:Nat) :=
  ⟨traversalCoefficient,coefficient_pos,avoiding_from_linear_rows ordinary_at_coefficient⟩

end
end SplayTraversal.Pattern
#print axioms SplayTraversal.Public.ordinary_preorder_traversal_linear
#print axioms SplayTraversal.Public.ordinary_preorder_time_linear
#print axioms SplayTraversal.Public.ordinary_preorder_rotations_linear
#print axioms SplayTraversal.Pattern.avoiding_permutation_linear
