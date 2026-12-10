import Geometry.TraversalSwitchCharacter
import Geometry.TraversalExtremal
import Geometry.TraversalRealize

/-! A five-column bound is used only on the rows adjacent to true forks.
The first support dimension of its rectangular extremal function is the
number of such rows, which is at most three times the actual fork count. -/
namespace DequeTraversal.Trace
open OrderedMatrix DequeSplit
noncomputable section

theorem cost_via_five {n : Nat} (A : Trace n) {B : Nat→Nat→Nat}
    (matrix : Bound AvoidFive B) :
    A.degreeOfDates (List.range n)≤switchFactor*
      (9*n+2*A.forkNeighborDates.length+4*B A.forkNeighborDates.length n) := by
  have s:=A.direction_changes_on_fork_neighbors
  have d:=A.selected_degree_via_five A.forkNeighborDates_nodup matrix
  apply Nat.le_trans A.cost_le_switches
  apply Nat.mul_le_mul_left
  omega

theorem genCost_via_five (T : Tree) (C : Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs)
    {B : Nat→Nat→Nat} (matrix : Bound AvoidFive B)
    (monotone : ∀ a b n,a≤b→B a n≤B b n) :
    T.genCost C xs 0≤switchFactor*(9*T.size+6*T.branchCount+4*B (3*T.branchCount) T.size) := by
  obtain ⟨A,cost,forks⟩:=realize_cost T C xs dim ord fresh
  have cert:=A.cost_via_five matrix
  have k:=A.forkNeighborDates_bound
  rw [forks] at k
  have price:=monotone _ _ T.size k
  rw [←cost]
  apply Nat.le_trans cert
  apply Nat.mul_le_mul_left
  omega

#print axioms genCost_via_five
end
end DequeTraversal.Trace
