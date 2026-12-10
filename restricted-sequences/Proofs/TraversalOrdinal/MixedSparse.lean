import Geometry.MixedDFSShape
import Geometry.MixedDFSPartial
import Geometry.MixedDFSHistory
import TraversalOrdinal.MixedTraversal
import TraversalOrdinal.LinearFootprint

/-! Exact cost up to absolute factors on a subset of the initial dictionary,
for preorder with independent left/right traversal priorities at each key. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit DequeSplit.Mixed DequeSplit.Fringe
open DequeGeometry DequeGeometry.GreedyStatic DequePathSearch
noncomputable section
open Classical

theorem sparse_rank : SparseRankBound coefficient := by
  intro Q dir bst t hs range old
  obtain ⟨F,sz,_,word⟩:=Cut.realize_mixed Q hs.length bst range (fun _=>0) dir
  obtain ⟨Z,eq⟩:=(F.mixedTimed t).genuine_cost hs 0
  have generic:=Classical.choose_spec DequeTraversal.Trace.generalized_linear (F.mixedTimed t) Z hs
    (by simp [sz]) (F.mixedTimed_ordered t) (F.mixedTimed_fresh t old)
  rw [eq,Cut.mixedTimed_size] at generic
  have main:=F.mixed_price t hs sz.symm old
  rw [word] at main
  calc _ ≤ _:= main
       _ ≤ coefficient*hs.length := by
         rw [coefficient,Nat.add_mul,←sz]
         exact Nat.add_le_add_right generic _

theorem arbitrary_names {α : Type} [LinearOrder α] (Q:BinaryTree α) (bst:Q.IsBST)
    (dir:α→Bool) (ks:List α) (ord:ks.Pairwise (·<·)) (legal:∀x∈Q.toKeyList,x∈ks)
    {G:History} {physical:List Int} (dim:physical.length=ks.length) {t c:Nat}
    (run:HistoryRun G physical t ((oriented Q dir).map ks.idxOf) c) : c≤coefficient*ks.length :=
  history_of_sparse_rank sparse_rank Q bst dir ks ord legal dim run

theorem exact_footprint (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (bst:Q.IsBST)
    (dir:Int→Bool) (legal:∀x∈Q.toKeyList,x∈P.inorder) {G:History} {c:Nat}
    (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((oriented Q dir).map P.inorder.idxOf) c) :
    let k:=(P.prune (oriented Q dir)).inorder.length
    k≤c ∧ c≤coefficient*k := by
  have all: ∀x∈oriented Q dir,x∈P.inorder:=fun x m=>legal x (mem_iff_mem_toKeyList.mp (oriented_mem.mp m))
  exact ⟨visited_support_lower P op _ all past run,
    footprint_of_sparse_rank sparse_rank P op Q bst dir legal past run⟩

theorem exact_execution (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (bst:Q.IsBST)
    (dir:Int→Bool) (legal:∀x∈Q.toKeyList,x∈P.inorder) :
    ∃G c,∃pts:List (Nat×Int),SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height ((oriented Q dir).map P.inorder.idxOf) c ∧
      (∀j,P.height≤j→j≤P.height+Q.num_nodes→Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧ c≤coefficient*(P.prune (oriented Q dir)).inorder.length ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+Q.num_nodes ∧ G.mark z j :=
  witness_of_sparse_rank sparse_rank P op Q bst dir legal

end
end GreedyTraversal.MixedDFS
#print axioms GreedyTraversal.MixedDFS.sparse_rank
#print axioms GreedyTraversal.MixedDFS.exact_footprint
#print axioms GreedyTraversal.MixedDFS.exact_execution
