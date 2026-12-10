import SplaySplit.GeometricPiece
import SplaySplit.GeometricPartition

/-! The global tunable fine-cell tariff for a full ordinary split plan.
Each actual source belongs to one geometric query piece. All physical
volume terms partition exactly, so their total coefficient is one. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section

private theorem pack {α : Type} (xs : List α) (fine population volume : α → Nat) (e D : Nat)
    (price : ∀ p ∈ xs, e * fine p ≤ D * population p + volume p) :
    e * (xs.map fine).sum ≤ D * (xs.map population).sum + (xs.map volume).sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    have one := price p (.head _)
    have tail := ih (fun next member => price next (.tail _ member))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

namespace CompletePlan

def geometricFine {T : Tree} (plan : CompletePlan T) :=
  ((all plan.queryTree).map (fun p => plan.retainedFine (keys p.top))).sum

theorem global_fine_tariff {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (e : Nat) (positive : 1 ≤ e) :
    e * plan.geometricFine ≤
      (4097 * (BranchTrace.centerScale e + e)) * T.num_nodes +
        (plan.rows.map (fun row => row.hits.card)).sum := by
  have bills := pack (all plan.queryTree) (fun p => plan.retainedFine (keys p.top))
    (fun p => (keys p.top).card) (fun p => plan.retainedVolume (keys p.top))
    e (4097 * (BranchTrace.centerScale e + e)) (fun p member =>
      plan.geometric_piece bst (parts_spec _ plan.queryTree (all_cap _) member).1 e positive)
  rw [plan.geometric_population_partition bst, plan.geometric_volume_partition bst] at bills
  exact bills

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.global_fine_tariff
