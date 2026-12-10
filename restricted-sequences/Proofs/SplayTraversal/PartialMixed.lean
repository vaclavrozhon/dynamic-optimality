import SplayTraversal.GapPairs
import SplayTraversal.GapEpochs

namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree SplayOrdinary Finset

/-- In any successful distinct 231-avoiding query word, at most 11m
physical pairs straddle the boundary just above the largest previous
key below the present query. The word may omit any dictionary keys. -/
theorem partial_mixed {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (avoid : Avoid231 w) (distinct : Function.Injective w) :
    ∑i : Fin m,mixed (boundary w i) (descend (splaySeq T w i.castSucc) (w i)).2 ≤ 11*m := by
  apply variable_mixed w bst has avoid distinct 9
  intro i
  rw [splaySeq_succ]
  exact row_mixed (seq_bst bst w i.castSucc) (seq_member (has i) w i.castSucc) (boundary_le w i)

#print axioms partial_mixed
end SplayTraversal.Physical.Gap
