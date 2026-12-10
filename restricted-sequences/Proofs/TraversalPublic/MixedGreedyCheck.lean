import TraversalPublic.MixedGreedySpecification
import TraversalPublic.GreedyCheck
import TraversalOrdinal.MixedWindow

/-! Match the points of the independent executable evaluator to the actual
ordinary geometric search history on mixed traversals and their windows. -/
namespace TraversalReview
open BinaryTree SplayTree DequeGeometry DequePathSearch DequeGeometry.GreedyStatic

private theorem converted_keys (P : BinaryTree Int) : (initialTree P).inorder=P.toKeyList := by
  induction P with
  | nil => rfl
  | node k l r il ir => simp [initialTree, SearchTree.inorder, toKeyList, il, ir]

private theorem word_agrees (Q : BinaryTree Int) (f : Int → Bool) :
    orientedPreorder f Q = DequeSplit.Mixed.oriented Q f := by
  induction Q with
  | nil => rfl
  | node x l r il ir => simp [orientedPreorder, DequeSplit.Mixed.oriented, il, ir]

private theorem converted_support (P : BinaryTree Int) (xs : List Int) :
    Greedy.supportSize P xs=((initialTree P).prune xs).inorder.length := by
  induction P generalizing xs with
  | nil => rfl
  | node a l r il ir =>
    cases xs with
    | nil => simp [Greedy.supportSize,initialTree,SearchTree.prune,SearchTree.inorder]
    | cons x xs => simp [Greedy.supportSize,initialTree,SearchTree.prune,SearchTree.inorder,il,ir]; omega

theorem mixed_greedy_window : MixedGreedyWindowBound := by
  refine ⟨GreedyTraversal.MixedDFS.coefficient+18,by omega,?_⟩
  intro P Q dir i n pb qb
  rw [word_agrees]
  dsimp only
  let T := initialTree P
  let w := ((DequeSplit.Mixed.oriented Q dir).drop i).take n
  intro legal
  have ord : T.Ordered := by
    simpa [T,SearchTree.Ordered,converted_keys] using (IsBST_iff_toKeyList_sorted P).mp pb
  have inP : ∀ x ∈ w, x ∈ P.toKeyList :=
    fun x xm => mem_iff_mem_toKeyList.mp (legal x xm)
  have inT : ∀ x ∈ w, x ∈ T.inorder := by simpa only [T,converted_keys] using inP
  obtain ⟨G,c,_,past,run,_,_,_,lo,hi,_⟩ :=
    GreedyTraversal.MixedDFS.window_exact_execution T ord Q qb dir i n inT
  have price := (greedy_agrees P pb w inP past run).1
  change Greedy.supportSize P w ≤ (Greedy.points P w).length ∧
    (Greedy.points P w).length ≤ _ * Greedy.supportSize P w
  rw [price,converted_support]
  exact ⟨lo,hi⟩

theorem mixed_greedy_sparse_traversal : SparseMixedGreedyTraversalBound := by
  obtain ⟨C,pos,all⟩ := mixed_greedy_window
  refine ⟨C,pos,?_⟩
  intro P Q f pb qb sub
  let w := orientedPreorder f Q
  have legal : ∀ x ∈ w, x ∈ P := fun x h => sub x (DequeSplit.Mixed.oriented_mem.mp
    (by simpa [w,word_agrees] using h))
  have whole := all P Q f 0 w.length pb qb
  simpa [w] using (whole (by simpa [w] using legal))

theorem mixed_greedy_traversal : MixedGreedyTraversalBound := by
  obtain ⟨C,pos,part⟩ := mixed_greedy_sparse_traversal
  refine ⟨C,pos,?_⟩
  intro P Q f pb qb same
  let w := orientedPreorder f Q
  have eq (x : Int) : x∈w ↔ x∈P.toKeyList := by
    change x∈orientedPreorder f Q ↔ _
    rw [word_agrees,DequeSplit.Mixed.oriented_mem,←mem_iff_mem_toKeyList]
    exact (same x).symm
  have ord : (initialTree P).Ordered := by
    simpa [SearchTree.Ordered,converted_keys] using (IsBST_iff_toKeyList_sorted P).mp pb
  have sub : P.toKeyList ⊆ ((initialTree P).prune w).inorder := by
    intro x xm
    apply legal_pruned (initialTree P) ord w _ x ((eq x).mpr xm)
    intro y ym
    simpa only [converted_keys] using (eq y).mp ym
  have sz : Greedy.supportSize P w=P.num_nodes := by
    rw [converted_support,num_nodes_eq_length_toKeyList]
    exact Nat.le_antisymm (by simpa only [converted_keys] using ((initialTree P).prune_sublist w).length_le)
      (((IsBST_iff_toKeyList_sorted P).mp pb).nodup.length_le_of_subset sub)
  have pay := part P Q f pb qb (fun x hx=>(same x).mpr hx)
  change Greedy.supportSize P w ≤ _ ∧ _ ≤ C * Greedy.supportSize P w at pay
  simpa only [sz] using pay

end TraversalReview
#print axioms TraversalReview.mixed_greedy_window
#print axioms TraversalReview.mixed_greedy_sparse_traversal
#print axioms TraversalReview.mixed_greedy_traversal
