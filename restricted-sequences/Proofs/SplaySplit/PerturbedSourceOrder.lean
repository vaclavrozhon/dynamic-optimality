import SplaySplit.PerturbedPlanRequests

/-! The literal split row sources are exactly the static preorder word.
Every source and hence every actual row occurs at a unique global date. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace CompletePlan

theorem sources {T : Tree} (plan : CompletePlan T) :
    plan.rows.map Row.source = SplayPath.preorder plan.queryTree := by
  induction plan with
  | empty => rfl
  | cut x l r present result left right ihl ihr =>
    simp only [rows, List.map_cons, List.map_append, queryTree, SplayPath.preorder, ihl, ihr]

theorem sources_nodup {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.rows.map Row.source).Nodup := by
  rw [plan.sources]
  exact (SplayPath.preorder_perm plan.queryTree).nodup_iff.2
    ((IsBST_iff_toKeyList_sorted _).1 (plan.query_bst bst)).nodup

theorem rows_injective {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    Function.Injective plan.rows.get := by
  have unique : plan.rows.Nodup := (plan.sources_nodup bst).of_map
  exact unique.injective_get

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.rows_injective
