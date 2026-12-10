import TraversalOrdinal.SharpWidth
import TraversalOrdinal.SparseSeed
import Geometry.TraversalSparseFive

/-! A second unconditional genuine traversal bound using the sharp
five-formation estimate and the smaller original sparse-width clock. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.ForkRecurrence DequeHeights DequeGeometry DequePathSearch SplayTree

def sharpSeedCoefficient := DequeTraversal.Trace.switchFactor*200000

theorem sharp_order_five : OrderFiveInput sharpSeedCoefficient := by
  intro T C xs dim ord fresh
  have bill := DequeTraversal.Trace.genCost_via_five T C xs dim ord fresh sharp_lists
    (fun _ _ _ h=>sharpMatrixPrice_mono h le_rfl)
  let b := T.branchCount
  have unit : b≤b*sparseWidth b := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (sparseWidth_pos b)
  have scale : 4100*2^alpha0 (4*(3*b)+1)*(3*b)≤49200*(b*sparseWidth b) := calc
    _ ≤ 4100*(4*sparseWidth b)*(3*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sharp_width b))
    _ = _ := by ring
  unfold sharpSeedCoefficient
  rw [Nat.mul_assoc]
  apply bill.trans
  apply Nat.mul_le_mul_left
  change 9*T.size+6*b+4*(T.size+4100*2^alpha0 (4*(3*b)+1)*(3*b))≤200000*(T.size+b*sparseWidth b)
  omega

theorem sharp_certified_seed : RawSeed rows (rawPrice sharpSeedCoefficient) :=
  first_row_from_order_five sharpSeedCoefficient sharp_order_five

theorem every_sharp_traversal {G : History} {keys : List Int} {t c : Nat}
    (T : DequeSplit.Tree) (dim : keys.length=T.size) (run : HistoryRun G keys t (T.preorder 0) c) :
    c≤(DequeSplit.Tree.runCoefficient+1)*(1+3*rawPrice sharpSeedCoefficient)*
      amp (rawPrice sharpSeedCoefficient)^(alphaOmega T.branchCount-1)*T.size+3*T.size := by
  have pos : 1≤rawPrice sharpSeedCoefficient := by
    unfold rawPrice clockRawPrice;apply Nat.mul_pos <;> omega
  exact history_diagonal rows (rawPrice sharpSeedCoefficient) pos sharp_certified_seed row_zero_small
    (fun d=>alphaOmega d-1) at_diagonal T dim run

theorem ordinary_sharp_traversal (start : SearchTree) (ord : start.Ordered) (T : DequeSplit.Tree)
    (dim : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height ≤ j → j ≤ start.height+T.size → Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      c≤(DequeSplit.Tree.runCoefficient+1)*(1+3*rawPrice sharpSeedCoefficient)*
        amp (rawPrice sharpSeedCoefficient)^(alphaOmega T.branchCount-1)*T.size+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height ≤ j ∧ j < start.height+T.size ∧ G.mark z j :=
  ordinary_from_order_five sharpSeedCoefficient sharp_order_five start ord T dim

#print axioms sharp_order_five
#print axioms every_sharp_traversal
#print axioms ordinary_sharp_traversal
end DequeTraversal.DiagonalPrune.MWYZ
