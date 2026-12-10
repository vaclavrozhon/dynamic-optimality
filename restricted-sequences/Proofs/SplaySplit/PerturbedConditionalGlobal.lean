import SplaySplit.PerturbedGeometricFine

/-! Exact remaining scalar obligations. The global same-plan fine tariff
and native volume bill are theorems; the raw and parent-calendar premises
below have not yet been instantiated for perturbed plans. This endpoint
is conditional and does not assert robust linearity. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree
noncomputable section

theorem absorb_budgets {N V L R K J D E P : Nat}
    (coarse : V ≤ 42*N + 8*L + R)
    (fine : 192*K ≤ D*N + E*R + V)
    (raw : 32*L ≤ 32*N + 192*K + 4096*J + V)
    (parents : 16384*J ≤ P*N + 4*V) :
    V ≤ (800+4*D+P)*N + (4*E+16)*R := by
  have first := Nat.mul_le_mul_left 4 coarse
  have next := Nat.mul_le_mul_left 4 raw
  have last := Nat.mul_le_mul_left 4 fine
  ring_nf at first next last parents ⊢
  omega

namespace CompletePlan

def visitVolume {T : Tree} (plan : CompletePlan T) :=
  (plan.rows.map (fun row => row.hits.card)).sum

def lossCount {T : Tree} (plan : CompletePlan T) :=
  (ContactLog.sites plan.rows.get).card

theorem conditional_linear {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {D E P J : Nat}
    (fine : 192*plan.geometricFine ≤ D*T.num_nodes + E*plan.extra + plan.visitVolume)
    (raw : 32*plan.lossCount ≤ 32*T.num_nodes + 192*plan.geometricFine + 4096*J + plan.visitVolume)
    (parents : 16384*J ≤ P*T.num_nodes + 4*plan.visitVolume) :
    plan.visitVolume ≤ (800+4*D+P)*T.num_nodes + (4*E+16)*plan.extra := by
  exact absorb_budgets (plan.volume_by_receipts bst) fine raw parents

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.absorb_budgets
#print axioms SplaySplit.Perturbed.CompletePlan.conditional_linear
