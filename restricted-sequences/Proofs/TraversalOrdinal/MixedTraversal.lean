import Geometry.MixedDFSOrdinary
import Geometry.MixedDFSNames
import Geometry.TraversalGenuine
import Geometry.TraversalLossLinear
import Geometry.PathRealize

/-! Ordinary geometric Greedy on every full rooted depth-first BST order.
The query tree chooses its first child independently at each key. The
geometric dictionary and its initial BST may have any shape. -/
namespace GreedyTraversal.MixedDFS
open DequeSplit DequeSplit.Mixed DequeHeights DequePathSearch DequeGeometry BinaryTree SplayTree
noncomputable section

def coefficient : Nat := Classical.choose DequeTraversal.Trace.generalized_linear + 6

theorem rank_cost (T : DequeSplit.Tree) (t : Int) (xs : List Int) (len : xs.length=T.size)
    (old : Below t xs) : searchCost t xs (word T 0) ≤ coefficient*T.size := by
  obtain ⟨ceiling,equal⟩ := (timed T t).genuine_cost xs 0
  have generic:=Classical.choose_spec DequeTraversal.Trace.generalized_linear (timed T t) ceiling xs
    (by simpa using len) (timed_ordered T t) (timed_fresh T t old)
  rw [equal,timed_size] at generic
  calc
    _ ≤ (timed T t).cost xs+6*T.size := (sandwich T t xs len old).2
    _ ≤ coefficient*T.size := by simpa only [coefficient,add_mul] using Nat.add_le_add_right generic (6*T.size)

theorem every_history (Q : BinaryTree Int) (bst : Q.IsBST) (firstRight : Int→Bool)
    {G : History} {keys : List Int} (same : Q.toKeyList=keys) {c t : Nat}
    (run : HistoryRun G keys t ((oriented Q firstRight).map keys.idxOf) c) :
    c ≤ coefficient*Q.num_nodes := by
  have ranks := rank_word Q bst firstRight 0
  simp only [Nat.zero_add,same] at ranks
  have dim : (keys.map (value G t)).length=(shape Q firstRight).size := by
    simp only [List.length_map,shape_size,num_nodes_eq_length_toKeyList,same]
  have old : Below (Int.ofNat (t+1)) (keys.map (value G t)) := by
    rintro _ hv
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hv
    have :=latest_le G t x
    change (latest G t x:Int)<((t+1:Nat):Int)
    omega
  rw [←run.cost_eq,ranks]
  simpa only [shape_size] using rank_cost (shape Q firstRight) _ _ dim old

theorem ordinary_execution (P : SearchTree) (op : P.Ordered) (Q : BinaryTree Int)
    (oq : Q.IsBST) (firstRight : Int→Bool) (same : Q.toKeyList=P.inorder) :
    ∃G c,∃points:List (Nat×Int),SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height ((oriented Q firstRight).map P.inorder.idxOf) c ∧
      (∀t, P.height≤t → t≤P.height+Q.num_nodes → Dictionary G t P.inorder) ∧
      points.Nodup ∧ points.length=c ∧ c ≤ coefficient*Q.num_nodes ∧
      ∀j z,(j,z)∈points ↔ P.height≤j ∧ j<P.height+Q.num_nodes ∧ G.mark z j := by
  let requests:=(oriented Q firstRight).map P.inorder.idxOf
  have rank:=rank_word Q oq firstRight 0
  simp only [Nat.zero_add,same] at rank
  have len:requests.length=Q.num_nodes:=by simp only [requests,rank,word_size,shape_size]
  have legal : ∀i∈requests,i<P.inorder.length := by
    intro i m
    change i∈(oriented Q firstRight).map P.inorder.idxOf at m
    rw [rank] at m
    have r:=(word_member _ _ m).2
    simpa only [Nat.zero_add,shape_size,num_nodes_eq_length_toKeyList,same] using r
  obtain ⟨G,c,past,run,ds⟩:=realize_searches P.initialHistory P.height P.inorder
    (P.initial_dictionary op) requests legal
  obtain ⟨ps,nd,fee,pts⟩:=run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa only [len] using ds,nd,fee,
    every_history Q oq firstRight same run,by simpa only [len] using pts⟩

end
end GreedyTraversal.MixedDFS
#print axioms GreedyTraversal.MixedDFS.ordinary_execution
