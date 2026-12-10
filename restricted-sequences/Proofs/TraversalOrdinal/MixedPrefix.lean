import TraversalOrdinal.MixedSparse

/-! A stopped, locally oriented traversal is a full mixed DFS on the
ancestor-closed part of the query tree which has already been issued. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit.Mixed DequeGeometry DequePathSearch

def prefixTree {α:Type} (f:α→Bool) : BinaryTree α → Nat → BinaryTree α
  | .nil,_ | _,0 => .nil
  | .node x l r,k+1 =>
    if f x then .node x (prefixTree f l (k-r.num_nodes)) (prefixTree f r k)
    else .node x (prefixTree f l k) (prefixTree f r (k-l.num_nodes))

theorem prefix_word {α:Type} (Q:BinaryTree α) (f:α→Bool) (k:Nat) :
    oriented (prefixTree f Q k) f = (oriented Q f).take k := by
  induction Q generalizing k with
  | nil => simp [prefixTree,oriented]
  | node x l r ih jh =>
    cases k with
    | zero => simp [prefixTree,oriented]
    | succ k =>
      cases h:f x <;> simp [prefixTree,h,oriented,ih,jh,List.take_append,oriented_length]

theorem prefix_keys {α:Type} (Q:BinaryTree α) (f:α→Bool) (k:Nat) :
    (prefixTree f Q k).toKeyList.Sublist Q.toKeyList := by
  induction Q generalizing k with
  | nil => simp [prefixTree]
  | node x l r ih jh =>
    cases k with
    | zero => exact List.nil_sublist _
    | succ k =>
      cases h:f x <;> simp only [prefixTree,h,Bool.false_eq_true,ite_false,ite_true,toKeyList,List.singleton_append,List.append_assoc]
      all_goals exact (ih _).append (List.Sublist.cons_cons _ (jh _))

theorem exact_prefix (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (bst:Q.IsBST)
    (dir:Int→Bool) (legal:∀x∈Q.toKeyList,x∈P.inorder) (i:Nat) {G:History} {c:Nat}
    (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height (((oriented Q dir).take i).map P.inorder.idxOf) c) :
    let k:=(P.prune ((oriented Q dir).take i)).inorder.length
    k≤c ∧ c≤coefficient*k := by
  rw [←prefix_word] at run ⊢
  have sub:=prefix_keys Q dir i
  apply exact_footprint P op _ ((IsBST_iff_toKeyList_sorted _).mpr
    (List.Pairwise.sublist sub ((IsBST_iff_toKeyList_sorted Q).mp bst))) dir _ past run
  exact fun x xm=>legal x (sub.subset xm)

end GreedyTraversal.MixedDFS
#print axioms GreedyTraversal.MixedDFS.exact_prefix
