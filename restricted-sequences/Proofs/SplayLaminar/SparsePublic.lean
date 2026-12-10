import SplayLaminar.SparsePublicMap
import SplayTraversal.AvoidingTree

/-! Actual searches in an arbitrary independently prescribed larger BST.
The word is injective, avoids 231 and may omit any dictionary ranks. -/
namespace SplayTraversal.Sparse
open SplayTraversal.Public SplayTraversal.Pattern SplayTree BinaryTree SplayPath
open SplayLaminar SplayLaminar.Preorder Finset Classical Solution.Ackermann
noncomputable section
variable {α : Type} [LinearOrder α]

theorem preorder_visits (P Q : BinaryTree α) (pb : P.IsBST) (qb : Q.IsBST)
    (has : ∀x∈Q,x∈P) :
    VisitCost P (preorder Q)≤32*(footprint P (preorder Q)).card+
      2^(64*alpha0 (2*Q.num_nodes+1))*Q.num_nodes := by
  let E:=from_trees P Q pb qb has
  obtain ⟨size,smaller,price⟩:=original P Q pb qb has
  change E.dates=Q.num_nodes at size
  change E.support.card≤(footprint P (preorder Q)).card at smaller
  change VisitCost P (preorder Q)=E.visits at price
  have bill:=E.sparse_preorder_visits
  rw [size] at bill
  exact price ▸ bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ smaller) _)

theorem avoiding_visits (P : BinaryTree α) (w : List α)
    (bst : P.IsBST) (unique : w.Nodup) (good : Avoids w) (has : ∀x∈w,x∈P) :
    VisitCost P w≤32*(footprint P w).card+2^(64*(alpha0 w.length+2))*w.length := by
  let Q:=inputTree w
  obtain ⟨qb,word⟩:=tree_of_avoids w unique good
  have same : preorder Q=w:=word
  have included (x : α) (xm : x∈Q) : x∈P :=
    has _ (same ▸ (preorder_perm Q).mem_iff.2 (mem_iff_mem_toKeyList.1 xm))
  have size : Q.num_nodes=w.length := by
    rw [num_nodes_eq_length_toKeyList,←(preorder_perm Q).length_eq,same]
  have prior:=preorder_visits P Q bst qb included
  rw [same,size] at prior
  apply prior.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) _)) _)
  exact Nat.mul_le_mul_left _ (doubled_diagonal _)

theorem avoiding_sequence_cost (P : BinaryTree α) (w : List α)
    (bst : P.IsBST) (unique : w.Nodup) (good : Avoids w) (has : ∀x∈w,x∈P) :
    splay.sequence_cost P w.get+w.length ≤
      (32*(footprint P w).card+2^(64*(alpha0 w.length+2))*w.length : Nat) := by
  have bill:=avoiding_visits P w bst unique good has
  rw [visit_eq] at bill
  rw [←rotation_cost_eq_sequence P w bst has]
  exact_mod_cast bill

#print axioms preorder_visits
#print axioms avoiding_visits
#print axioms avoiding_sequence_cost
end
end SplayTraversal.Sparse
