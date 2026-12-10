import Geometry.TraversalOrdinalTransfer
import TraversalOrdinal.MWYZPruning

/-! Uses the exact bundled Greedy history on an arbitrary starting BST
and the literal inverse functions of MWYZ commit 2b2f071. Only a
generalized sparse alpha-one seed is accepted. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.ForkRecurrence DequeHeights DequeGeometry DequePathSearch SplayTree

theorem row_zero_small (d : Nat) (small : d≤4) : rows.row 0 d≤1 := by
  change starIterate (alphaHierarchy 0) d ≤ 1
  rw [starIterate.eq_1];simp [small]

theorem actual_named_preorder (D : Nat) (dp : 1≤D)
    (seed : ∀(T : DequeSplit.Tree) (C : Ceilings) (xs : List Int),
      xs.length=T.size → T.ordered → T.Fresh xs →
      T.genCost C xs 0 ≤ D*(T.size+T.branchCount*alphaHierarchy 1 T.branchCount))
    (start : SearchTree) (ord : start.Ordered) (T : DequeSplit.Tree)
    (dim : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height ≤ j → j ≤ start.height+T.size → Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      c≤(DequeSplit.Tree.runCoefficient+1)*(1+3*D)*amp D^(alphaOmega T.branchCount-1)*T.size+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height ≤ j ∧ j < start.height+T.size ∧ G.mark z j := by
  exact actual_preorder_diagonal rows D dp seed row_zero_small (fun d=>alphaOmega d-1)
    at_diagonal start ord T dim

#print axioms actual_named_preorder
end DequeTraversal.DiagonalPrune.MWYZ
