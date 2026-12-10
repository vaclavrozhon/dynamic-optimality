import SplaySplit.PerturbedGeometricTableGeometry
import SplaySplit.PerturbedCalendarBudget
import SplaySplit.PerturbedConditionalGlobal

/-! Complete parent-table estimate on one literal ordinary split plan.
Every mark is witnessed by a true losing contact of plan.rows. The
same visitVolume is used in the native receipt and fine-cell estimates. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
namespace CompletePlan

def parentLevels {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :=
  levels (plan.skeleton bst)

def parentTableSize {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :=
  ∑ j ∈ range (plan.parentLevels bst), ((plan.calendar bst).marks j).card

theorem visitPoints_volume {T : Tree} (plan : CompletePlan T) :
    (visitPoints plan.rows.get).card = plan.visitVolume := by
  have same := congrArg (fun rs : List Row => (rs.map (fun r => r.hits.card)).sum)
    (List.ofFn_get plan.rows)
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at same
  exact (visitPoints_card plan.rows.get).trans same

theorem global_parent_budget {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (k : Nat) (positive : 0 < k) :
    k * plan.parentTableSize bst ≤
      2 * k * (1 + 2 * k) * T.num_nodes + 4 * plan.visitVolume := by
  let H := plan.skeleton bst
  have population : H.dates = T.num_nodes := (plan.skeleton_dates bst).trans plan.length
  have bound : ∀ u ∈ (plan.calendar bst).roots,
      (plan.calendar bst).level u < plan.parentLevels bst :=
    fun _ member => within_levels H member
  have density : ∀ j < plan.parentLevels bst,
      1024^j * ((plan.calendar bst).roots.filter (fun u => (plan.calendar bst).level u = j)).card
        ≤ T.num_nodes := by
    intro j _
    exact (geometric_density H j).trans_eq population
  have price := (plan.calendar bst).marks_budget (plan.calendar_coordinates bst)
    (plan.calendar_nested bst) (plan.parentLevels bst) T.num_nodes k positive bound density
    (fun j _ => plan.calendar_bracket bst j)
  rw [plan.visitPoints_volume] at price
  exact price

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.visitPoints_volume
#print axioms SplaySplit.Perturbed.CompletePlan.global_parent_budget
