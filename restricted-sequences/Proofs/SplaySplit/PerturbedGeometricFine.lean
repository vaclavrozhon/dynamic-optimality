import SplaySplit.PerturbedGeometricPiece
import SplaySplit.PerturbedGeometricPartition

/-! The complete same-plan global fine tariff. Extra fees first partition
by physical atom keys, then by the unique source piece. Thus one global
actual extra budget suffices, independently of the number of pieces. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section

private theorem pack {α : Type} (xs : List α)
    (fine population extra volume : α → Nat) (e D C : Nat)
    (price : ∀ p ∈ xs, e * fine p ≤ D * population p + C * extra p + volume p) :
    e * (xs.map fine).sum ≤ D * (xs.map population).sum +
      C * (xs.map extra).sum + (xs.map volume).sum := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    have one := price p (.head _)
    have tail := ih (fun next member => price next (.tail _ member))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

namespace CompletePlan

def geometricFine {T : Tree} (plan : CompletePlan T) :=
  ((all plan.queryTree).map (fun p => plan.retainedFine (keys p.top))).sum

theorem global_fine_tariff {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    (e : Nat) (positive : 1 ≤ e) :
    e * plan.geometricFine ≤
      (4097 * (BranchTrace.centerScale e + e)) * T.num_nodes +
        BranchTrace.centerScale e * plan.extra +
          (plan.rows.map (fun row => row.hits.card)).sum := by
  have bills := pack (all plan.queryTree) (fun p => plan.retainedFine (keys p.top))
    (fun p => (keys p.top).card) (fun p => plan.retainedExtra (keys p.top))
    (fun p => plan.retainedVolume (keys p.top))
    e (4097 * (BranchTrace.centerScale e + e)) (BranchTrace.centerScale e)
    (fun p member => plan.geometric_piece bst
      (parts_spec _ plan.queryTree (all_cap _) member).1 e positive)
  rw [plan.geometric_population_partition bst,plan.geometric_extra_partition bst,
    plan.geometric_volume_partition bst] at bills
  exact bills

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.global_fine_tariff
