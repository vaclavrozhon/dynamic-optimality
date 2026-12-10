import SplaySplit.RawBudget

/-! Assemble the complete native ordinary-Splay split bound. All raw
calendar and parent-table premises are now theorems on the same actual
CompletePlan. The existential fine coefficient is hidden before scalar
assembly to avoid elaborating the choice-defined local constant. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace CompletePlan

theorem uniform_fine96 : ∃ D : Nat, ∀ {T : Tree} (plan : CompletePlan T) (bst : T.IsBST),
    96 * plan.geometricFine ≤ D * T.num_nodes + plan.visitVolume := by
  refine ⟨4097 * (BranchTrace.centerScale 96 + 96), ?_⟩
  intro T plan bst
  exact plan.global_fine_tariff bst 96 (by decide)

theorem visits_linear : ∃ C : Nat, 0 < C ∧
    ∀ {T : Tree} (plan : CompletePlan T), T.IsBST → plan.visitVolume ≤ C * T.num_nodes := by
  obtain ⟨D, fine⟩ := uniform_fine96
  refine ⟨100 + D + 2048 * 8193, by omega, ?_⟩
  intro T plan bst
  have raw : 16 * plan.lossCount ≤ 16 * T.num_nodes + 96 * plan.geometricFine +
      1024 * plan.parentTableSize bst + plan.visitVolume :=
    plan.global_raw_budget bst 16 (by decide)
  have parents : 4096 * plan.parentTableSize bst ≤
      (8192 * 8193) * T.num_nodes + 4 * plan.visitVolume :=
    plan.global_parent_budget bst 4096 (by decide)
  exact plan.conditional_linear bst (fine plan bst) raw parents

end CompletePlan

/-- Every prefix and every interleaving of the actual post-Splay children.
The old auxiliary height and record count are unrestricted because they
do not affect any actual Splay choice or rotation. -/
theorem native_split_linear : ∃ C : Nat, 0 < C ∧
    ∀ {T : Tree} (bst : T.IsBST) {h : Date.Height} {t m a z : Nat},
      TraversalReview.SplaySplit.Run t [(T, h)] m a z → a + m ≤ C * T.num_nodes := by
  obtain ⟨C, positive, full⟩ := CompletePlan.visits_linear
  refine ⟨C, positive, ?_⟩
  intro T bst h t m a z run
  obtain ⟨plan, _, _, _, visits⟩ := complete_actual run bst
  exact visits.trans (full plan bst)

end
end SplaySplit
#print axioms SplaySplit.CompletePlan.visits_linear
#print axioms SplaySplit.native_split_linear
