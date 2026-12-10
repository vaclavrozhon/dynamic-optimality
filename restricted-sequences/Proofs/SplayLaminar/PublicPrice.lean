import SplayLaminar.PublicBound
import Splay.PublicPathCost

/-! The same order-uniform estimate using AlgoLib's own sequence cost.
Every request is successful because the two BSTs contain the same keys. -/
namespace SplayTraversal.Public
open BinaryTree SplayTree SplayPath Solution.Ackermann
noncomputable section

theorem ordinary_preorder_sequence_cost : ∃B : Nat,∀{α : Type}[LinearOrder α] (P Q : BinaryTree α),
    P.IsBST → Q.IsBST → P.toKeyList=Q.toKeyList →
    splay.sequence_cost P (preorder Q).get+P.num_nodes ≤
      (2^(B*alpha0 (2*(forks Q).length+1))*P.num_nodes : Nat) := by
  obtain ⟨B,price⟩:=ordinary_preorder_visits
  refine ⟨B,?_⟩
  intro α inst P Q pb qb same
  have has (x : α) (xm : x∈preorder Q) : x∈P := by
    rw [mem_iff_mem_toKeyList,same]
    exact (preorder_perm Q).mem_iff.1 xm
  have size : (preorder Q).length=P.num_nodes := by
    rw [num_nodes_eq_length_toKeyList,same]
    exact (preorder_perm Q).length_eq
  have bound:=price P Q pb qb same
  rw [visit_eq,size] at bound
  rw [←rotation_cost_eq_sequence P (preorder Q) pb has]
  exact_mod_cast bound

#print axioms ordinary_preorder_sequence_cost
end
end SplayTraversal.Public
