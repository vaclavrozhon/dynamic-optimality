import SplaySplit.PerturbedPlanRows

/-! The existing input-only query geometry has exactly the same dates
and request subtrees as the actual physical split log. Its ordinary
access states are not used by this identification. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder
noncomputable section
namespace CompletePlan

theorem requestAt_get {T : Tree} (plan : CompletePlan T) (i : Fin plan.rows.length) :
    some (plan.requestAt i) = (requests plan.queryTree)[i.val]? := by
  have index : i.val < plan.entries.length := by rw [plan.entries_length]; exact i.isLt
  have same := congrArg (fun qs : List Request => qs[i.val]?) plan.entries_requests
  simp only [List.getElem?_map, List.getElem?_eq_getElem index, Option.map_some] at same
  simpa only [requestAt, entryAt, List.get_eq_getElem] using same

theorem skeleton_dates {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.skeleton bst).dates = plan.rows.length := by
  let H := plan.skeleton bst
  have history := congrArg List.length (trace_keys H.initial (requests H.input))
  simp only [List.length_map] at history
  change H.dates = (requests plan.queryTree).length at history
  have entries := congrArg List.length plan.entries_requests
  simp only [List.length_map] at entries
  have rows := plan.entries_length
  exact history.trans (entries.symm.trans rows)

theorem skeleton_row {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) : (plan.skeleton bst).row i.val = plan.requestAt i := by
  let H := plan.skeleton bst
  have valid : i.val < H.dates := by rw [plan.skeleton_dates bst]; exact i.isLt
  have same := congrArg (fun qs : List Request => qs[i.val]?) (trace_keys H.initial (requests H.input))
  change (H.events.map Event.request)[i.val]? = (requests plan.queryTree)[i.val]? at same
  simp only [List.getElem?_map, List.getElem?_eq_getElem valid, Option.map_some] at same
  have actual : some (H.events[i.val]'valid).request = some (plan.requestAt i) :=
    same.trans (plan.requestAt_get i).symm
  change (H.atDate i.val).request = _
  rw [H.at_eq valid]
  exact Option.some.inj actual

def skeletonDate {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) : Fin (plan.skeleton bst).dates :=
  ⟨i.val, by rw [plan.skeleton_dates bst]; exact i.isLt⟩

theorem skeleton_source {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) :
    ((plan.skeleton bst).row (plan.skeletonDate bst i).val).key = (plan.rows.get i).source := by
  rw [plan.source_at]
  exact congrArg Request.key (plan.skeleton_row bst i)

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.skeleton_dates
#print axioms SplaySplit.Perturbed.CompletePlan.skeleton_row
