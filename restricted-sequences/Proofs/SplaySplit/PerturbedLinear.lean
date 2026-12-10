import SplaySplit.PerturbedRawBudget
import SplaySplit.PerturbedChronology
import SplaySplit.PerturbedParentUnsigned

/-! Full robust linearity for the actual optional-single split process.
All coarse, fine, raw and parent estimates concern exactly one native
tree/source/packing row log. Prefix completion preserves R exactly. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace CompletePlan

theorem uniform_fine192 : ∃ D E : Nat,
    ∀ {T : Tree} (plan : CompletePlan T) (bst : T.IsBST),
      192*plan.geometricFine ≤ D*T.num_nodes + E*plan.extra + plan.visitVolume := by
  refine ⟨4097*(BranchTrace.centerScale 192+192),BranchTrace.centerScale 192,?_⟩
  intro T plan bst
  exact plan.global_fine_tariff bst 192 (by decide)

theorem visits_linear : ∃ C : Nat, 0 < C ∧
    ∀ {T : Tree} (plan : CompletePlan T), T.IsBST →
      plan.visitVolume ≤ C*(T.num_nodes+plan.extra) := by
  obtain ⟨D,E,fine⟩ := uniform_fine192
  let A := 800+4*D+(32768*32769)
  let B := 4*E+16
  refine ⟨A+B,by dsimp [A,B]; omega,?_⟩
  intro T plan bst
  have raw : 32*plan.lossCount ≤ 32*T.num_nodes + 192*plan.geometricFine +
      4096*plan.parentTableSize bst + plan.visitVolume :=
    plan.global_raw_budget bst 32 (by decide)
  have parents : 16384*plan.parentTableSize bst ≤
      (32768*32769)*T.num_nodes + 4*plan.visitVolume :=
    plan.global_parent_budget bst 16384 (by decide)
  have bill := plan.conditional_linear bst (fine plan bst) raw parents
  change plan.visitVolume ≤ A*T.num_nodes+B*plan.extra at bill
  have first := Nat.mul_le_mul_right T.num_nodes (show A ≤ A+B by omega)
  have second := Nat.mul_le_mul_right plan.extra (show B ≤ A+B by omega)
  exact bill.trans ((Nat.add_le_add first second).trans_eq (Nat.mul_add ..).symm)

end CompletePlan

/-- Every actual prefix, with arbitrary component interleaving, genuine
daughter trees, and any auxiliary clocks. R counts only nonterminal
single chunks; the ordinary final zig is free of this meter. -/
theorem robust_split_linear : ∃ C : Nat, 0 < C ∧
    ∀ {T : Tree} (bst : T.IsBST) {h : Date.Height} {t m a z R : Nat},
      Run t [(T,h)] m a z R → a+m ≤ C*(T.num_nodes+R) := by
  obtain ⟨C,positive,full⟩ := CompletePlan.visits_linear
  refine ⟨C,positive,?_⟩
  intro T bst h t m a z R run
  obtain ⟨plan,_,extra,visits⟩ := run.complete_volume bst
  have bound := full plan bst
  rw [extra] at bound
  exact visits.trans bound

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.visits_linear
#print axioms SplaySplit.Perturbed.robust_split_linear
