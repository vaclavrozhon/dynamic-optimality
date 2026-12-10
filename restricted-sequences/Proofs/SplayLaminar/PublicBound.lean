import SplayLaminar.Traversal
import SplayLaminar.PublicTraversal

/-! Ordinary bottom-up Splay on the preorder of a second independent BST.
The explicit parameter is the number of nodes in the input tree having
both a left and a right child. -/
namespace SplayTraversal.Public
open SplayTree BinaryTree SplayPath SplayLaminar.Preorder Solution.Ackermann
noncomputable section

theorem ordinary_preorder_visits : ∃B : Nat,∀{α : Type}[LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → P.toKeyList=Q.toKeyList →
    VisitCost P (preorder Q) ≤ 2^(B*alpha0 (2*(forks Q).length+1))*P.num_nodes := by
  obtain ⟨B,bound⟩:=Execution.ordinary_traversal
  refine ⟨B,fun P Q pb qb same=>?_⟩
  exact bound_from_native (fun d n=>2^(B*alpha0 (2*d+1))*n) (fun H _=>bound H) P Q pb qb same

#print axioms ordinary_preorder_visits
end
end SplayTraversal.Public
