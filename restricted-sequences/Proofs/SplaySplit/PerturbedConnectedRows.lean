import SplaySplit.PerturbedStaticDates
import SplayLaminar.GeometricLayout

/-! Static connected-piece geometry on the actual dated split rows.
An intermediate ancestor of a common future key stays in the same upper
piece when both endpoint sources are retained in that piece. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
noncomputable section
namespace CompletePlan

theorem row_in_subtree {T A : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (whole : WholeSubtree A plan.queryTree) (i : Fin plan.rows.length)
    (source : (plan.rows.get i).source ∈ A) : plan.requestAt i ∈ requests A := by
  let H := plan.skeleton bst
  have present : H.word (plan.skeletonDate bst i) ∈ A := by
    change ((plan.skeleton bst).row i.val).key ∈ A
    rw [plan.skeleton_row bst i, ←plan.source_at i]
    exact source
  have found := (H.subtree_row_mem whole (plan.skeletonDate bst i)).2 present
  change (plan.skeleton bst).row i.val ∈ requests A at found
  rw [plan.skeleton_row bst i] at found
  exact found

theorem component_convex {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (i : Fin plan.rows.length) {a y b : Nat} (left : a ∈ (plan.rows.get i).tree)
    (right : b ∈ (plan.rows.get i).tree) (onInput : y ∈ T) (ay : a ≤ y) (yb : y ≤ b) :
    y ∈ (plan.rows.get i).tree := by
  apply (plan.support_at i y).2
  have yq : y ∈ plan.queryTree := by
    rw [mem_iff_mem_toKeyList, plan.query_keys]
    exact mem_iff_mem_toKeyList.1 onInput
  exact whole_convex (plan.query_bst bst) (request_branch (plan.requestAt_mem i))
    ((plan.support_at i a).1 left) ((plan.support_at i b).1 right) yq ay yb

theorem middle_source_in_top {T A U : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (whole : WholeSubtree A plan.queryTree) (top : Top U A)
    {l h r : Fin plan.rows.length} {y : Nat} (lh : l ≤ h) (hr : h ≤ r)
    (left : (plan.rows.get l).source ∈ U) (right : (plan.rows.get r).source ∈ U)
    (ly : y ∈ (plan.rows.get l).tree) (hy : y ∈ (plan.rows.get h).tree)
    (ry : y ∈ (plan.rows.get r).tree) : (plan.rows.get h).source ∈ U := by
  rcases lh.eq_or_lt with eq | strictLeft
  · simpa only [←eq] using left
  rcases hr.eq_or_lt with eq | strictRight
  · simpa only [eq] using right
  have leftWithin := request_branch (plan.row_in_subtree bst whole l (top.retains left))
  have down := plan.earlier_contains bst strictLeft ly hy
  have middleWithin := trans_whole down leftWithin
  have middleSource : (plan.rows.get h).source ∈ A := by
    rw [plan.source_at h]
    exact middleWithin.key_mem (request_key _)
  have laterWithin := plan.earlier_contains bst strictRight hy ry
  have laterKey : (plan.rows.get r).source ∈ (plan.requestAt h).tree := by
    rw [plan.source_at r]
    exact laterWithin.key_mem (request_key _)
  rw [plan.source_at h]
  exact top.closed (subtree_ordered whole (plan.query_bst bst)) (plan.requestAt h)
    (plan.row_in_subtree bst whole h middleSource) _ right laterKey

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.middle_source_in_top
#print axioms SplaySplit.Perturbed.CompletePlan.component_convex
