import SplaySplit.PerturbedCalendarUnsigned
import SplaySplit.PerturbedGeometricMarks

namespace SplaySplit.Perturbed.CompletePlan
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section

theorem global_parent_budget_unsigned {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (k : Nat) (positive : 0 < k) :
    k * plan.parentTableSize bst ≤ 2*k*(1+k)*T.num_nodes + 2*plan.visitVolume := by
  let H := plan.skeleton bst
  have population : H.dates = T.num_nodes := (plan.skeleton_dates bst).trans plan.length
  have result := (plan.calendar bst).unsigned_marks_budget (plan.calendar_coordinates bst)
    (plan.calendar_nested bst) (plan.parentLevels bst) T.num_nodes k positive
    (fun _ member => within_levels H member)
    (fun j _ => (geometric_density H j).trans_eq population)
    (fun j _ => plan.calendar_bracket bst j)
  rw [plan.visitPoints_volume] at result
  exact result

end
end SplaySplit.Perturbed.CompletePlan
#print axioms SplaySplit.Perturbed.Calendar.unsigned_level
#print axioms SplaySplit.Perturbed.CompletePlan.global_parent_budget_unsigned
