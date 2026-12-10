import Geometry.TraversalLossFinish
import Geometry.TraversalPieceGlobal

/-! Linear traversal in the independently lowered strict-record split
model. The cost includes the source on every row. -/
namespace DequeTraversal.Trace
open DequeSplit

theorem generalized_linear :
    ∃ c : Nat, ∀ (T : Tree) (C : Ceilings) (xs : List Int),
      xs.length=T.size → T.ordered → T.Fresh xs → T.genCost C xs 0 ≤ c*T.size :=
  ⟨276+12*Fringe.Cut.pieceRate 1024, generalized_of_cells _ native_cells_linear⟩

end DequeTraversal.Trace
#print axioms DequeTraversal.Trace.generalized_linear
