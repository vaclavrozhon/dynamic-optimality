import Geometry.MixedWindowHistory
import TraversalOrdinal.MixedWindowKeys

/-! A contiguous interval of an independently oriented BST traversal may
start on a fresh arbitrary initial dictionary containing only its requested
keys. The cost is within absolute constant factors of its initial path union. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit.Mixed
open DequeGeometry DequeGeometry.GreedyStatic DequePathSearch
noncomputable section

private theorem price (α:Type) [LinearOrder α] : WindowPrice α (coefficient+18) := window_keys

theorem window_arbitrary_names {α:Type} [LinearOrder α] (Q:BinaryTree α) (bst:Q.IsBST)
    (dir:α→Bool) (i k:Nat) (keys:List α) (ord:keys.Pairwise (·<·))
    (legal:∀x∈((oriented Q dir).drop i).take k,x∈keys)
    {G:History} {physical:List Int} (dim:physical.length=keys.length) {t c:Nat}
    (run:HistoryRun G physical t ((((oriented Q dir).drop i).take k).map keys.idxOf) c) :
    c≤(coefficient+18)*keys.length :=
  window_history (price α) Q bst dir i k keys ord legal dim run

theorem window_exact_footprint (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (bst:Q.IsBST)
    (dir:Int→Bool) (i k:Nat) (legal:∀x∈((oriented Q dir).drop i).take k,x∈P.inorder)
    {G:History} {c:Nat} (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((((oriented Q dir).drop i).take k).map P.inorder.idxOf) c) :
    let support:=(P.prune (((oriented Q dir).drop i).take k)).inorder.length
    support≤c ∧ c≤(coefficient+18)*support :=
  window_footprint_of_price (price Int) P op Q bst dir i k legal past run

theorem window_exact_execution (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (bst:Q.IsBST)
    (dir:Int→Bool) (i k:Nat) (legal:∀x∈((oriented Q dir).drop i).take k,x∈P.inorder) :
    let w:=((oriented Q dir).drop i).take k
    let support:=(P.prune w).inorder.length
    ∃G c,∃pts:List (Nat×Int), SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height (w.map P.inorder.idxOf) c ∧
      (∀j,P.height≤j→j≤P.height+w.length→Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧ support≤c ∧ c≤(coefficient+18)*support ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+w.length ∧ G.mark z j :=
  window_execution_of_price (price Int) P op Q bst dir i k legal

end
end GreedyTraversal.MixedDFS
#print axioms GreedyTraversal.MixedDFS.window_exact_footprint
#print axioms GreedyTraversal.MixedDFS.window_exact_execution
