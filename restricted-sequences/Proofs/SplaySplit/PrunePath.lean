import SplaySplit.WordRun
import SplayTraversal.PruneFootprint

/-! A key retained by whole-subtree pruning has its ENTIRE original
search path retained. Thus exact native Splay and its true split
children commute with pruning, with no change of pairing parity. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
theorem prune_key_kept (p : α → Bool) {T : BinaryTree α} {x : α}
    (present : x ∈ prune p T) : p x = true :=
  (List.mem_filter.1 ((prune_keys p T).subset (mem_iff_mem_toKeyList.1 present))).2

theorem prune_path_kept (p : α → Bool) {T : BinaryTree α} {x : α}
    (bst : T.IsBST) (present : x ∈ prune p T) : ∀ y ∈ SplayTraversal.Physical.visited T x, p y = true := by
  induction T with
  | nil => simp [prune] at present
  | node k l r ihl ihr =>
    by_cases keep : p k = true
    · simp only [prune, keep, ite_true] at present
      rcases mem_node_iff.1 present with same | left | right
      · subst x
        intro y hit
        have same : y = k := by simpa only [SplayTraversal.Physical.visited, ite_true, List.mem_singleton] using hit
        simpa only [same] using keep
      · have below := lt_of_IsBST_left _ _ _ bst (prune_mem p left)
        have rest := ihl (IsBST_left_of_IsBST bst) left
        intro y hit
        have alternatives : y = k ∨ y ∈ SplayTraversal.Physical.visited l x := by simpa only
          [SplayTraversal.Physical.visited, below.ne, ite_false, below, ite_true, List.mem_cons] using hit
        exact alternatives.elim (fun same => same ▸ keep) (fun inside => rest y inside)
      · have above := gt_of_IsBST_right _ _ _ bst (prune_mem p right)
        have rest := ihr (IsBST_right_of_IsBST bst) right
        intro y hit
        have alternatives : y = k ∨ y ∈ SplayTraversal.Physical.visited r x := by simpa only
          [SplayTraversal.Physical.visited, above.ne', ite_false, above.not_gt, List.mem_cons] using hit
        exact alternatives.elim (fun same => same ▸ keep) (fun inside => rest y inside)
    · simp [prune, keep] at present

theorem prune_path_length (p : α → Bool) {T : BinaryTree α} {x : α}
    (bst : T.IsBST) (present : x ∈ prune p T) :
    (descend (prune p T) x).2.length = (descend T x).2.length := by
  have path := congrArg List.length (prune_visited p (prune_path_kept p bst present))
  rw [visited_native (prune_bst p T bst) present,
    visited_native bst (prune_mem p present)] at path
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_singleton] at path
  omega

theorem prune_split_shape (p : α → Bool) {T l r : BinaryTree α} {x : α}
    (bst : T.IsBST) (present : x ∈ prune p T) (result : splay T x = .node x l r) :
    splay (prune p T) x = .node x (prune p l) (prune p r) := by
  rw [←prune_splay p bst (prune_mem p present) (prune_path_kept p bst present), result]
  simp only [prune, prune_key_kept p present, ite_true]

theorem prune_split_left (p : α → Bool) {T l r : BinaryTree α} {x y : α}
    (bst : T.IsBST) (source : x ∈ prune p T) (result : splay T x = .node x l r)
    (inside : y ∈ l) (before : y ∈ prune p T) : y ∈ prune p l := by
  have ordered := IsBST_splay T x bst
  rw [result] at ordered
  have below := lt_of_IsBST_left _ _ _ ordered inside
  have after : y ∈ splay (prune p T) x := by
    rw [mem_iff_mem_toKeyList, toKeyList_splay]
    exact mem_iff_mem_toKeyList.1 before
  rw [prune_split_shape p bst source result] at after
  rcases mem_node_iff.1 after with same | left | right
  · exact (below.ne same).elim
  · exact left
  · exact (lt_asymm below (gt_of_IsBST_right _ _ _ ordered (prune_mem p right))).elim

theorem prune_split_right (p : α → Bool) {T l r : BinaryTree α} {x y : α}
    (bst : T.IsBST) (source : x ∈ prune p T) (result : splay T x = .node x l r)
    (inside : y ∈ r) (before : y ∈ prune p T) : y ∈ prune p r := by
  have ordered := IsBST_splay T x bst
  rw [result] at ordered
  have above := gt_of_IsBST_right _ _ _ ordered inside
  have after : y ∈ splay (prune p T) x := by
    rw [mem_iff_mem_toKeyList, toKeyList_splay]
    exact mem_iff_mem_toKeyList.1 before
  rw [prune_split_shape p bst source result] at after
  rcases mem_node_iff.1 after with same | left | right
  · exact (above.ne' same).elim
  · exact (lt_asymm (lt_of_IsBST_left _ _ _ ordered (prune_mem p left)) above).elim
  · exact right

end SplaySplit
#print axioms SplaySplit.prune_path_kept
#print axioms SplaySplit.prune_split_shape
#print axioms SplaySplit.prune_split_left
