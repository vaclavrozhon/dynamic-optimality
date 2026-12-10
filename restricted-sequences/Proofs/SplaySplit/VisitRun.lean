import SplaySplit.PruneWord
import SplayLaminar.SparsePublicMap

/-! A split word with its exact finite union of actually visited keys.
Keeping all actual visits permits exact whole-subtree pruning without
assuming initial ancestor coverage. This gives a converse static-hull
inclusion independently of the linear upper bound. -/
namespace TraversalReview
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

inductive SplitVisitRun {α : Type} [LinearOrder α] :
    List (BinaryTree α) → List α → Nat → Finset α → Prop where
  | stop (forest : List (BinaryTree α)) : SplitVisitRun forest [] 0 ∅
  | split {forest rest : List (BinaryTree α)} {T l r : BinaryTree α}
      {x : α} {word : List α} {a : Nat} {seen : Finset α}
      (choose : forest.Perm (T :: rest)) (present : x ∈ T)
      (result : splay T x = .node x l r)
      (next : SplitVisitRun (l :: r :: rest) word a seen) :
      SplitVisitRun forest (x :: word) ((descend T x).2.length + a)
        ((SplayTraversal.Physical.visited T x).toFinset ∪ seen)

namespace OrdinarySplitWord
variable {α : Type} [LinearOrder α]

theorem record_visits {forest : List (BinaryTree α)} {word : List α} {a : Nat}
    (run : OrdinarySplitWord forest word a) : ∃ seen, SplitVisitRun forest word a seen := by
  induction run with
  | stop forest => exact ⟨∅, .stop forest⟩
  | split choose present result next ih =>
    obtain ⟨seen, recorded⟩ := ih
    exact ⟨_, .split choose present result recorded⟩

end OrdinarySplitWord

namespace SplitVisitRun
variable {α : Type} [LinearOrder α]

theorem erase {forest : List (BinaryTree α)} {word : List α} {a : Nat} {seen : Finset α}
    (run : SplitVisitRun forest word a seen) : OrdinarySplitWord forest word a := by
  induction run with
  | stop forest => exact .stop forest
  | split choose present result next ih => exact .split choose present result ih

private theorem child_bst {forest rest : List (BinaryTree α)} {T l r : BinaryTree α} {x : α}
    (ordered : ∀ U ∈ forest, U.IsBST) (choose : forest.Perm (T :: rest))
    (result : splay T x = .node x l r) : ∀ U ∈ l :: r :: rest, U.IsBST := by
  have after := IsBST_splay T x (ordered T (choose.mem_iff.2 (.head _)))
  rw [result] at after
  intro U member
  rcases List.mem_cons.1 member with rfl | more
  · exact IsBST_left_of_IsBST after
  rcases List.mem_cons.1 more with rfl | unchanged
  · exact IsBST_right_of_IsBST after
  · exact ordered U (choose.mem_iff.2 (.tail _ unchanged))

theorem card_le_cost {forest : List (BinaryTree α)} {word : List α} {a : Nat} {seen : Finset α}
    (run : SplitVisitRun forest word a seen) :
    (∀ U ∈ forest, U.IsBST) → seen.card ≤ a + word.length := by
  induction run with
  | stop forest => simp
  | @split forest rest T l r x word a seen choose present result next ih =>
    intro ordered
    have tail := ih (child_bst ordered choose result)
    have bst := ordered T (choose.mem_iff.2 (.head _))
    have row : (SplayTraversal.Physical.visited T x).toFinset.card ≤ (descend T x).2.length + 1 := by
      rw [visited_native bst present]
      exact (List.toFinset_card_le _).trans_eq (by simp)
    have union := card_union_le (SplayTraversal.Physical.visited T x).toFinset seen
    simp only [List.length_cons]
    omega

theorem pruned_actual (p : α → Bool)
    {forest : List (BinaryTree α)} {word : List α} {a : Nat} {seen : Finset α}
    (run : SplitVisitRun forest word a seen) :
    (∀ U ∈ forest, U.IsBST) → (∀ y ∈ seen, p y = true) →
      OrdinarySplitWord (forest.map (prune p)) word a := by
  induction run with
  | stop forest => exact fun _ _ => .stop _
  | @split forest rest T l r x word a seen choose present result next ih =>
    intro ordered kept
    have bst := ordered T (choose.mem_iff.2 (.head _))
    have path : ∀ y ∈ SplayTraversal.Physical.visited T x, p y = true :=
      fun y hit => kept y (mem_union_left _ (List.mem_toFinset.2 hit))
    have sourceHit : x ∈ SplayTraversal.Physical.visited T x := by
      rw [visited_native bst present]
      exact List.mem_append_right _ (.head _)
    have source : x ∈ prune p T := visited_mem ((prune_visited p path).symm ▸ sourceHit)
    have shape := SplaySplit.prune_split_shape p bst source result
    have tail : OrdinarySplitWord (prune p l :: prune p r :: rest.map (prune p)) word a :=
      ih (child_bst ordered choose result) (fun y member => kept y (mem_union_right _ member))
    have perm : (forest.map (prune p)).Perm (prune p T :: rest.map (prune p)) :=
      choose.map (prune p)
    have mapped : OrdinarySplitWord (forest.map (prune p)) (x :: word)
        ((descend (prune p T) x).2.length + a) := .split perm source shape tail
    rw [SplaySplit.prune_path_length p bst source] at mapped
    exact mapped

theorem initial_hull_subset {T : BinaryTree α} {word : List α} {a : Nat} {seen : Finset α}
    (run : SplitVisitRun [T] word a seen) (bst : T.IsBST) :
    SplayTraversal.Sparse.footprint T word ⊆ seen := by
  let p := fun y => decide (y ∈ seen)
  have ordered : ∀ U ∈ [T], U.IsBST := by
    intro U member
    obtain rfl := List.mem_singleton.1 member
    exact bst
  have thin := run.pruned_actual p ordered (fun y member => decide_eq_true member)
  have plain : OrdinarySplitWord [prune p T] word a := by
    simpa only [List.map_cons, List.map_nil] using thin
  intro y member
  obtain ⟨x, requested, hit⟩ := mem_biUnion.1 member
  have inWord := List.mem_toFinset.1 requested
  exact of_decide_eq_true (SplaySplit.prune_path_kept p bst (plain.initial_present x inWord)
    y (List.mem_toFinset.1 hit))

end SplitVisitRun
end
end TraversalReview
#print axioms TraversalReview.OrdinarySplitWord.record_visits
#print axioms TraversalReview.SplitVisitRun.pruned_actual
#print axioms TraversalReview.SplitVisitRun.initial_hull_subset
