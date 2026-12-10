import SplayLaminar.SparseGeometricLower
import SplayLaminar.SparsePublic

/-! Transfer of a native partial-traversal estimate to independent input
trees on any linearly ordered type. Costs on both sides count the original
physical search path on every row, including its requested key. -/
namespace SplayTraversal.Sparse
open BinaryTree SplayTree SplayPath SplayTraversal.Public SplayTraversal.Pattern
open SplayLaminar.Preorder
noncomputable section

abbrev PartialLinearPrice (C:Nat) := ∀E:PartialExecution,E.visits ≤ C*(E.support.card+E.dates)

theorem partial_preorder_from_rows {C:Nat} (bill:PartialLinearPrice C) {α:Type} [LinearOrder α]
    (P Q:BinaryTree α) (pb:P.IsBST) (qb:Q.IsBST) (includes:∀x∈Q,x∈P) :
    VisitCost P (preorder Q) ≤ C*((footprint P (preorder Q)).card+Q.num_nodes) := by
  let E:=from_trees P Q pb qb includes
  obtain ⟨size,foot,visits⟩:=original P Q pb qb includes
  change E.dates=Q.num_nodes at size
  change E.support.card≤(footprint P (preorder Q)).card at foot
  change VisitCost P (preorder Q)=E.visits at visits
  rw [visits]
  exact (bill E).trans (Nat.mul_le_mul_left _ (Nat.add_le_add foot size.le))

theorem partial_avoiding_from_rows {C:Nat} (bill:PartialLinearPrice C) {α:Type} [LinearOrder α]
    (P:BinaryTree α) (w:List α) (bst:P.IsBST) (nodup:w.Nodup) (avoids:Avoids w) (has:∀x∈w,x∈P) :
    (footprint P w).card ≤ VisitCost P w ∧
    VisitCost P w ≤ (2*C)*(footprint P w).card ∧
    splay.sequence_cost P w.get + w.length = (VisitCost P w : ℝ) := by
  let Q:=inputTree w
  obtain ⟨qb,ord⟩:=tree_of_avoids w nodup avoids
  have same:preorder Q=w:=ord
  have included (x:α) (xm:x∈Q) : x∈P:=
    has _ (same ▸ (preorder_perm Q).mem_iff.2 (mem_iff_mem_toKeyList.1 xm))
  have size:Q.num_nodes=w.length:=by
    rw [num_nodes_eq_length_toKeyList,←(preorder_perm Q).length_eq,same]
  have upper:=partial_preorder_from_rows bill P Q bst qb included
  rw [same,size] at upper
  have length:=distinct_footprint P w bst has nodup
  refine ⟨footprint_le_visits P w bst has,?_,?_⟩
  · apply upper.trans
    calc
      _ ≤ C*((footprint P w).card+(footprint P w).card) := Nat.mul_le_mul_left _ (Nat.add_le_add_left length _)
      _ = _ :=by ring
  · rw [←rotation_cost_eq_sequence P w bst has,visit_eq,Nat.cast_add]

#print axioms partial_preorder_from_rows
#print axioms partial_avoiding_from_rows
end
end SplayTraversal.Sparse
