import SplaySplit.PrunePath

/-! Exact pruning of a chronological ordinary split word. The invariant
only says that every remaining requested key survives in its pruned
component. No fixed-dictionary Splay history is substituted. -/
namespace TraversalReview.OrdinarySplitWord
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
variable {α : Type} [LinearOrder α]

theorem pruned (p : α → Bool) {forest : List (BinaryTree α)} {word : List α} {a : Nat}
    (run : OrdinarySplitWord forest word a) :
    (∀ T ∈ forest, T.IsBST) →
    (∀ T ∈ forest, ∀ x ∈ word, x ∈ T → x ∈ prune p T) →
      OrdinarySplitWord (forest.map (prune p)) word a := by
  induction run with
  | stop forest => exact fun _ _ => .stop _
  | @split forest rest T l r x word a choose present result next ih =>
    intro ordered covered
    have rootMem : T ∈ forest := choose.mem_iff.2 (.head _)
    have bst := ordered T rootMem
    have source : x ∈ prune p T := covered T rootMem x (.head _) present
    have shape := SplaySplit.prune_split_shape p bst source result
    have after := IsBST_splay T x bst
    rw [result] at after
    have oldKeys : ∀ y ∈ (.node x l r : BinaryTree α), y ∈ T := by
      intro y member
      have keys := toKeyList_splay T x
      rw [result] at keys
      exact mem_iff_mem_toKeyList.2 (keys ▸ mem_iff_mem_toKeyList.1 member)
    have tailBST : ∀ U ∈ l :: r :: rest, U.IsBST := by
      intro U member
      rcases List.mem_cons.1 member with rfl | more
      · exact IsBST_left_of_IsBST after
      rcases List.mem_cons.1 more with rfl | unchanged
      · exact IsBST_right_of_IsBST after
      · exact ordered U (choose.mem_iff.2 (.tail _ unchanged))
    have tailCovered : ∀ U ∈ l :: r :: rest, ∀ y ∈ word, y ∈ U → y ∈ prune p U := by
      intro U member y requested within
      rcases List.mem_cons.1 member with rfl | more
      · have before := covered T rootMem y (.tail _ requested) (oldKeys y (.left within))
        exact SplaySplit.prune_split_left p bst source result within before
      rcases List.mem_cons.1 more with rfl | unchanged
      · have before := covered T rootMem y (.tail _ requested) (oldKeys y (.right within))
        exact SplaySplit.prune_split_right p bst source result within before
      · exact covered U (choose.mem_iff.2 (.tail _ unchanged)) y (.tail _ requested) within
    have tail : OrdinarySplitWord (prune p l :: prune p r :: rest.map (prune p)) word a :=
      ih tailBST tailCovered
    have perm : (forest.map (prune p)).Perm (prune p T :: rest.map (prune p)) :=
      choose.map (prune p)
    have mapped : OrdinarySplitWord (forest.map (prune p)) (x :: word)
        ((descend (prune p T) x).2.length + a) := .split perm source shape tail
    rw [SplaySplit.prune_path_length p bst source] at mapped
    exact mapped

end TraversalReview.OrdinarySplitWord
#print axioms TraversalReview.OrdinarySplitWord.pruned
