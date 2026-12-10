import Geometry.TraversalLossCost
import Geometry.TraversalRealize

/-! Conversion from the literal contact calendar to an arbitrary generalized
split with its inherited weak heights and independent clipped thresholds. -/
namespace DequeTraversal.Trace
open DequeSplit
noncomputable section

theorem generalized_of_cells (rate : Nat)
    (cellBound : ∀ (T : Tree) (C : Ceilings) (xs : List Int),
      xs.length=T.size → T.ordered → T.Fresh xs → ∀ A : Trace T.size,
      A.Segment 0 (T.preorder 0) →
      (List.range T.size).map A.touchedRanks = T.genRows C xs 0 →
      (A.cells (forShape T)).card ≤ rate*T.size)
    (T : Tree) (C : Ceilings) (xs : List Int) (dim : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) :
    T.genCost C xs 0 ≤ (276+12*rate)*T.size := by
  obtain ⟨A,seg,rows,_⟩ := realize_schedule T C xs dim ord fresh
  have G := StaticSchedule.of_segment seg
  have ledger := loss_cost_cells G
  have fine := cellBound T C xs dim ord fresh A seg rows
  have count : T.genCost C xs 0 = A.degreeOfDates (List.range T.size) := by
    rw [Tree.genCost,←rows,degreeOfDates,List.map_map]
    rfl
  rw [count]
  calc
    _ ≤ 276*T.size + 12*(A.cells (forShape T)).card := ledger
    _ ≤ 276*T.size + 12*(rate*T.size) := Nat.add_le_add_left (Nat.mul_le_mul_left _ fine) _
    _ = _ := by ring

end
end DequeTraversal.Trace
