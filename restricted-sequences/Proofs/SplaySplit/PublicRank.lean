import SplaySplit.PublicCanonical
import Splay.PathRank

/-! Order-preserving relabeling of the independent split specification.
It preserves each search path length and each actual post-Splay child,
so the Nat theorem applies to every linearly ordered finite dictionary. -/
namespace TraversalReview
open BinaryTree SplayTree
noncomputable section
namespace OrdinarySplitRun
variable {α β : Type} [LinearOrder α] [LinearOrder β]

theorem map_run (f : α → β) (names : List α)
    (strict : ∀ x ∈ names, ∀ y ∈ names, x < y → f x < f y)
    {forest : List (BinaryTree α)} {m a : Nat} (run : OrdinarySplitRun forest m a) :
    (∀ T ∈ forest, ∀ y ∈ T, y ∈ names) →
      OrdinarySplitRun (forest.map (fun T => T.map f)) m a := by
  induction run with
  | stop forest => exact fun _ => .stop _
  | @split forest rest T l r x m a choose present result next ih =>
    intro supported
    have known : ∀ U ∈ T :: rest, ∀ y ∈ U, y ∈ names :=
      fun U member => supported U (choose.mem_iff.2 member)
    have head : ∀ y ∈ T, y ∈ names := known T (.head _)
    have xIn := head x present
    have compare (y : α) (member : y ∈ T) : f x < f y ↔ x < y := by
      constructor
      · intro smaller
        rcases lt_trichotomy x y with left | equal | right
        · exact left
        · exact (lt_irrefl _ (equal ▸ smaller)).elim
        · exact (lt_asymm smaller (strict y (head y member) x xIn right)).elim
      · exact strict x xIn y (head y member)
    have equal (y : α) (member : y ∈ T) : f x = f y ↔ x = y := by
      constructor
      · intro same
        rcases lt_trichotomy x y with left | equal | right
        · exact ((compare y member).2 left).ne same |>.elim
        · exact equal
        · exact (strict y (head y member) x xIn right).ne same.symm |>.elim
      · exact congrArg f
    have search := SplaySearch.Rank.preserves_search f x T equal compare
    have input : f x ∈ T.map f := by
      rw [mem_iff_mem_toKeyList, SplaySearch.Rank.map_keys]
      exact List.mem_map.2 ⟨x, mem_iff_mem_toKeyList.1 present, rfl⟩
    have shape : splay (T.map f) (f x) = .node (f x) (l.map f) (r.map f) := by
      rw [search.2, result]
      rfl
    have back : ∀ y ∈ (.node x l r : BinaryTree α), y ∈ T := by
      intro y member
      have keys := toKeyList_splay T x
      rw [result] at keys
      exact mem_iff_mem_toKeyList.2 (keys ▸ mem_iff_mem_toKeyList.1 member)
    have children : ∀ U ∈ l :: r :: rest, ∀ y ∈ U, y ∈ names := by
      intro U member y within
      rcases List.mem_cons.1 member with rfl | later
      · exact head y (back y (.left within))
      rcases List.mem_cons.1 later with rfl | remainder
      · exact head y (back y (.right within))
      · exact known U (.tail _ remainder) y within
    have tail : OrdinarySplitRun (l.map f :: r.map f :: rest.map (fun U => U.map f)) m a :=
      ih children
    have perm : (forest.map (fun U : BinaryTree α => U.map f)).Perm
        (T.map f :: rest.map (fun U : BinaryTree α => U.map f)) :=
      choose.map (fun U : BinaryTree α => U.map f)
    have mapped : OrdinarySplitRun (forest.map (fun U => U.map f)) (m + 1)
        ((descend (T.map f) (f x)).2.length + a) :=
      OrdinarySplitRun.split perm input shape tail
    rw [search.1] at mapped
    exact mapped

end OrdinarySplitRun

private theorem finite_rank_strict {α : Type} [LinearOrder α]
    (names : List α) (sorted : names.Pairwise (· < ·)) :
    ∀ x ∈ names, ∀ y ∈ names, x < y →
      SplaySearch.Rank.rank names x < SplaySearch.Rank.rank names y := by
  intro x xm y ym smaller
  have xi := List.idxOf_lt_length_iff.2 xm
  have yi := List.idxOf_lt_length_iff.2 ym
  have atX := List.getElem_idxOf xi
  have atY := List.getElem_idxOf yi
  have order : names.idxOf x < names.idxOf y := by
    rcases Nat.lt_trichotomy (names.idxOf x) (names.idxOf y) with left | equal | right
    · exact left
    · have same : names[names.idxOf x] = names[names.idxOf y] := by simp only [equal]
      exact smaller.ne (atX.symm.trans (same.trans atY)) |>.elim
    · have reverse := sorted.rel_getElem_of_lt yi xi right
      rw [atX, atY] at reverse
      exact (lt_asymm smaller reverse).elim
  simpa only [SplaySearch.Rank.rank, Nat.add_lt_add_iff_right] using order

theorem splay_split : SplaySplitBound := by
  obtain ⟨C, positive, bound⟩ := ordinary_split_nat
  refine ⟨C, positive, ?_⟩
  intro α inst T bst m a run
  let names := T.toKeyList
  let f := SplaySearch.Rank.rank names
  have sorted := (IsBST_iff_toKeyList_sorted T).1 bst
  have strict := finite_rank_strict names sorted
  have ranked : (T.map f).IsBST := by
    rw [IsBST_iff_toKeyList_sorted, SplaySearch.Rank.map_keys, List.pairwise_map]
    exact sorted.imp_of_mem (fun hx hy less => strict _ hx _ hy less)
  have supported : ∀ U ∈ [T], ∀ y ∈ U, y ∈ names := by
    intro U member
    obtain rfl := List.mem_singleton.1 member
    exact fun _ within => mem_iff_mem_toKeyList.1 within
  have mapped := run.map_run f names strict supported
  have final := bound (T.map f) ranked mapped
  have size : (T.map f).num_nodes = T.num_nodes := by
    simp only [num_nodes_eq_length_toKeyList, SplaySearch.Rank.map_keys, List.length_map]
  simpa only [size] using final

end
end TraversalReview
#print axioms TraversalReview.OrdinarySplitRun.map_run
#print axioms TraversalReview.splay_split
