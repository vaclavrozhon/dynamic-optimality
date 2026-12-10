import SplaySplit.PerturbedSubplan
import SplayLaminar.GeometricBands

/-! Apply the complete physical retained-piece tariff to each literal
geometric query piece. The matching subplan has the exact same retained
row states as the full execution, including every passive-key visit. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
namespace CompletePlan

theorem geometric_piece {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {p : Piece} (correct : Correct plan.queryTree p) (e : Nat) (positive : 1 ≤ e) :
    e * plan.retainedFine (keys p.top) ≤
      (4097 * (BranchTrace.centerScale e + e)) * (keys p.top).card +
        BranchTrace.centerScale e * plan.retainedExtra (keys p.top) +
        plan.retainedVolume (keys p.top) := by
  obtain ⟨S, part, ordered, query, log⟩ := plan.subplan bst correct.whole
  have top : Top p.top part.queryTree := by simpa only [query] using correct.kept
  have closed : (part.skeleton ordered).Closed (keys p.top) :=
    native_closed (part.skeleton ordered) top
  have forks : (part.skeleton ordered).forkNames (keys p.top) = forksOf p.top :=
    native_forks (part.skeleton ordered) top
  have within : ∀ x ∈ keys p.top, x ∈ p.ambient := fun _ xm =>
    correct.kept.retains (keys_mem.1 xm)
  have some : ∃ z ∈ keys p.top, z ∈ S := by
    have key : ∃ z, z ∈ p.top := by
      cases eq : p.top with
      | nil => exact (correct.live eq).elim
      | node x l r => exact ⟨x, .here⟩
    obtain ⟨z, zm⟩ := key
    have qz : z ∈ part.queryTree := by rw [query]; exact correct.kept.retains zm
    refine ⟨z, keys_mem.2 zm, ?_⟩
    rw [mem_iff_mem_toKeyList, ←part.query_keys]
    exact mem_iff_mem_toKeyList.1 qz
  have raw := part.retained_fine_tariff ordered closed some e positive
  rw [forks, plan.subplan_retainedFine part log within,
    plan.subplan_retainedVolume part log within,plan.subplan_retainedExtra part log within] at raw
  have count : 4 * (forksOf p.top).card + 5 ≤ 4097 := by
    have small := correct.forks
    dsimp only [base] at small
    omega
  have scale := Nat.mul_le_mul_right (keys p.top).card
    (Nat.mul_le_mul_left (BranchTrace.centerScale e + e) count)
  calc
    _ ≤ _ := raw
    _ ≤ ((BranchTrace.centerScale e + e) * 4097) * (keys p.top).card +
        BranchTrace.centerScale e * plan.retainedExtra (keys p.top) +
        plan.retainedVolume (keys p.top) := Nat.add_le_add_right (Nat.add_le_add_right scale _) _
    _ = _ := by ring

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.geometric_piece
