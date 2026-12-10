import TraversalPublic.SplitWordSpecification
import AlgoLib.DataStructures.SplayTree.Correctness

/-! The explicit requested word has the same dense split semantics, and
every one of its requests belongs to an initial component. -/
namespace TraversalReview.OrdinarySplitWord
open BinaryTree SplayTree
variable {α : Type} [LinearOrder α]

theorem erase {forest : List (BinaryTree α)} {word : List α} {a : Nat}
    (run : OrdinarySplitWord forest word a) : OrdinarySplitRun forest word.length a := by
  induction run with
  | stop forest => exact .stop forest
  | split choose present result next ih =>
    simpa only [List.length_cons] using OrdinarySplitRun.split choose present result ih

theorem source_initial {forest : List (BinaryTree α)} {word : List α} {a : Nat}
    (run : OrdinarySplitWord forest word a) : ∀ y ∈ word, ∃ T ∈ forest, y ∈ T := by
  induction run with
  | stop forest => simp
  | @split forest rest T l r x word a choose present result next ih =>
    intro y member
    rcases List.mem_cons.1 member with rfl | later
    · exact ⟨T, choose.mem_iff.2 (.head _), present⟩
    obtain ⟨U, member, within⟩ := ih y later
    have back : ∀ z ∈ (.node x l r : BinaryTree α), z ∈ T := by
      intro z inside
      have keys := toKeyList_splay T x
      rw [result] at keys
      exact mem_iff_mem_toKeyList.2 (keys ▸ mem_iff_mem_toKeyList.1 inside)
    rcases List.mem_cons.1 member with rfl | tail
    · exact ⟨T, choose.mem_iff.2 (.head _), back y (.left within)⟩
    rcases List.mem_cons.1 tail with rfl | unchanged
    · exact ⟨T, choose.mem_iff.2 (.head _), back y (.right within)⟩
    · exact ⟨U, choose.mem_iff.2 (.tail _ unchanged), within⟩

theorem initial_present {T : BinaryTree α} {word : List α} {a : Nat}
    (run : OrdinarySplitWord [T] word a) : ∀ x ∈ word, x ∈ T := by
  intro x member
  obtain ⟨U, only, within⟩ := run.source_initial x member
  obtain rfl := List.mem_singleton.1 only
  exact within

end TraversalReview.OrdinarySplitWord
#print axioms TraversalReview.OrdinarySplitWord.erase
#print axioms TraversalReview.OrdinarySplitWord.initial_present
