import SplaySplit.PerturbedBranchPhysical
import SplaySplit.PerturbedPlanRows

/-! The actual global sleeping interval. An intermediate row touching a
key in the future receiving component must contain the sleeping anchor,
so the native one-branch cone exclusion applies on the complete log. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace CompletePlan

theorem global_sleeping {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a v k : Fin plan.rows.length} {y z : Nat}
    (c : ContactLog.Contact plan.rows.get a v y) (ak : a < k) (kv : k < v)
    (lower : min y (plan.rows.get v).source ≤ z) (upper : z ≤ max y (plan.rows.get v).source) :
    z ∉ (plan.rows.get k).hits := by
  intro hit
  have ay : y ∈ (plan.rows.get a).tree := visited_mem (List.mem_toFinset.1 c.first)
  have vy : y ∈ (plan.rows.get v).tree := visited_mem (List.mem_toFinset.1 c.second)
  have kz : z ∈ (plan.rows.get k).tree := visited_mem (List.mem_toFinset.1 hit)
  have zInput := plan.row_key (List.get_mem _ _) kz
  have vz := plan.between_future bst vy zInput lower upper
  have ky := plan.earlier_anchor bst kv kz vz vy
  have yInput := plan.row_key (List.get_mem _ _) ay
  obtain ⟨B⟩ := plan.branch_log bst yInput
  exact B.sleeping c ay vy ky ak kv lower upper hit

theorem global_inner_order {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a v k : Fin plan.rows.length} {y z boundary : Nat}
    (c : ContactLog.Contact plan.rows.get a v y) (ak : a < k) (kv : k < v)
    (seen : z ∈ (plan.rows.get k).hits) :
    ((plan.rows.get v).source ≤ boundary → boundary ≤ z → y < z) ∧
      (boundary ≤ (plan.rows.get v).source → z ≤ boundary → z < y) := by
  constructor <;> intro lower upper <;> by_contra! bad
  · exact plan.global_sleeping bst c ak kv (by omega) (by omega) seen
  · exact plan.global_sleeping bst c ak kv (by omega) (by omega) seen

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.global_sleeping
#print axioms SplaySplit.Perturbed.CompletePlan.global_inner_order
