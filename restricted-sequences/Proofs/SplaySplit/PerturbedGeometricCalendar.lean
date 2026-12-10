import SplaySplit.PerturbedCalendar
import SplaySplit.PerturbedStaticDates
import SplayLaminar.GeometricPhysical

/-! The concrete parent calendar of the actual split log. Existing query
geometry supplies only roots, entries, piece levels and input-subtree
membership. Every calendar witness is an actual split LossSite. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
namespace CompletePlan

def calendar {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) : Calendar plan.rows.get where
  roots := (layout (plan.skeleton bst)).roots
  parent := (layout (plan.skeleton bst)).parent
  cut := (layout (plan.skeleton bst)).cut
  level := (layout (plan.skeleton bst)).level
  inside := (layout (plan.skeleton bst)).inside
  owner := fun i => (layout (plan.skeleton bst)).owner (plan.skeletonDate bst i)

theorem static_member {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) {y : Nat} (member : y ∈ (plan.rows.get i).tree) :
    y ∈ ((plan.skeleton bst).row (plan.skeletonDate bst i).val).tree := by
  change y ∈ ((plan.skeleton bst).row i.val).tree
  rw [plan.skeleton_row bst i]
  exact (plan.support_at i y).1 member

theorem static_word {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) :
    (plan.skeleton bst).word (plan.skeletonDate bst i) = (plan.rows.get i).source :=
  plan.skeleton_source bst i

theorem calendar_coordinates {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.calendar bst).Coordinates := by
  let H := plan.skeleton bst
  have old := geometric_coordinates H
  refine ⟨?_, old.inject, old.separate⟩
  intro a member
  have dates : H.dates = plan.rows.length := plan.skeleton_dates bst
  have bound := old.bound member
  change (layout H).cut a < plan.rows.length + 1
  omega

theorem calendar_nested {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.calendar bst).Nested := by
  let H := plan.skeleton bst
  have old := geometric_nested H
  refine ⟨old.parent_mem, old.parent_level, old.parent_first, old.earlier, old.includes, ?_⟩
  intro u member site inside before different
  have physical : site.target ∈ (plan.rows.get site.donor).tree :=
    visited_mem (List.mem_toFinset.1 site.contact.first)
  have input := plan.static_member bst site.donor physical
  exact fresh_parent_before H member input inside before different

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.calendar_coordinates
#print axioms SplaySplit.Perturbed.CompletePlan.calendar_nested
