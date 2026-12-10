import SplayLaminar.PublicTraversal
import SplayTraversal.AvoidingTree
import Splay.PublicPathCost

/-! Preserve the coefficient when lifting a cost for native Nat-rank traces
to independently prescribed BSTs on any linearly ordered key type. -/
namespace SplayTraversal.Public
open BinaryTree SplayTree SplayPath SplayLaminar.Preorder
noncomputable section

abbrev LinearRowBound (C:Nat) := ∀H:Execution,H.rowCost H.allRows ≤ C*H.dates

theorem visits_from_linear_rows {C:Nat} (bound:LinearRowBound C) {α:Type} [LinearOrder α]
    (P Q:BinaryTree α) (pb:P.IsBST) (qb:Q.IsBST) (same:P.toKeyList=Q.toKeyList) :
    VisitCost P (preorder Q) ≤ C*P.num_nodes := by
  apply bound_from_native (fun _ n=>C*n) _ P Q pb qb same
  intro H _
  rw [←H.actual_cost]
  exact_mod_cast bound H

theorem preorder_sequence_and_visits {α:Type} [LinearOrder α] (P Q:BinaryTree α)
    (pb:P.IsBST) (same:P.toKeyList=Q.toKeyList) :
    splay.sequence_cost P (preorder Q).get + P.num_nodes = (VisitCost P (preorder Q) : ℝ) := by
  have has (key:α) (member:key∈preorder Q) : key∈P:=by
    rw [mem_iff_mem_toKeyList,same]
    exact (preorder_perm Q).mem_iff.1 member
  have n:(preorder Q).length=P.num_nodes:=by
    rw [num_nodes_eq_length_toKeyList,same]
    exact (preorder_perm Q).length_eq
  rw [←rotation_cost_eq_sequence P (preorder Q) pb has,visit_eq,n,Nat.cast_add]

theorem preorder_rotations_eq_visits_sub {α:Type} [LinearOrder α] (P Q:BinaryTree α)
    (same:P.toKeyList=Q.toKeyList) :
    RotationCost P (preorder Q) = VisitCost P (preorder Q)-P.num_nodes := by
  have n:(preorder Q).length=P.num_nodes:=by
    rw [num_nodes_eq_length_toKeyList,same]
    exact (preorder_perm Q).length_eq
  rw [visit_eq,n,Nat.add_sub_cancel]

theorem sequence_from_linear_rows {C:Nat} (bound:LinearRowBound C) {α:Type} [LinearOrder α]
    (P Q:BinaryTree α) (pb:P.IsBST) (qb:Q.IsBST) (same:P.toKeyList=Q.toKeyList) :
    splay.sequence_cost P (preorder Q).get + P.num_nodes ≤ (C*P.num_nodes : Nat) := by
  rw [preorder_sequence_and_visits P Q pb same]
  exact_mod_cast visits_from_linear_rows bound P Q pb qb same

end
end SplayTraversal.Public

namespace SplayTraversal.Pattern
open BinaryTree SplayTree SplayPath SplayTraversal.Public
noncomputable section

theorem avoiding_from_linear_rows {C:Nat} (bound:LinearRowBound C) {α:Type} [LinearOrder α]
    (P:BinaryTree α) (w:List α) (bst:P.IsBST) (perm:w.Perm P.toKeyList) (avoid:Avoids w) :
    VisitCost P w ≤ C*w.length ∧ splay.sequence_cost P w.get+w.length ≤ (C*w.length:Nat) := by
  let Q:=inputTree w
  have sortP:=(IsBST_iff_toKeyList_sorted P).1 bst
  obtain ⟨qb,word⟩:=tree_of_avoids w (perm.nodup_iff.2 sortP.nodup) avoid
  have wordQ: preorder Q=w := word
  have same:P.toKeyList=Q.toKeyList:=by
    apply List.Perm.eq_of_pairwise (le:=fun (a b:α)=>a≤b) (fun _ _ _ _=>le_antisymm)
      (sortP.imp (fun h=>h.le)) (((IsBST_iff_toKeyList_sorted _).1 qb).imp (fun h=>h.le))
    apply perm.symm.trans
    have kv:=preorder_perm Q
    rw [wordQ] at kv
    exact kv
  have n:P.num_nodes=w.length:=by rw [num_nodes_eq_length_toKeyList,perm.length_eq]
  have vis:=visits_from_linear_rows bound P Q bst qb same
  rw [wordQ,n] at vis
  refine ⟨vis,?_⟩
  rw [←rotation_cost_eq_sequence P w bst (fun x xm=>mem_iff_mem_toKeyList.2 (perm.mem_iff.1 xm))]
  rw [visit_eq] at vis
  exact_mod_cast vis

end
end SplayTraversal.Pattern
#print axioms SplayTraversal.Public.visits_from_linear_rows
#print axioms SplayTraversal.Public.preorder_sequence_and_visits
#print axioms SplayTraversal.Public.preorder_rotations_eq_visits_sub
#print axioms SplayTraversal.Public.sequence_from_linear_rows
#print axioms SplayTraversal.Pattern.avoiding_from_linear_rows
