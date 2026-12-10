import SplaySplit.Chronology
import SplaySplit.LoggedRun

/-! A full recursive split plan stores the literal physical state at every
request-tree vertex. Every finite chronological prefix can be completed
without additional rotations by splitting the current roots of unfinished
components. This gives a full query BST without changing its rotation bill.
No ordinary fixed-dictionary access history is substituted for these states. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

inductive CompletePlan : Tree → Type where
  | empty : CompletePlan .nil
  | cut {T : Tree} (x : Nat) (l r : Tree) (present : x ∈ T)
      (result : splay T x = .node x l r)
      (left : CompletePlan l) (right : CompletePlan r) : CompletePlan T

namespace CompletePlan

def queryTree : {T : Tree} → CompletePlan T → Tree
  | _, .empty => .nil
  | _, .cut x _ _ _ _ left right => .node x left.queryTree right.queryTree

def rotations : {T : Tree} → CompletePlan T → Nat
  | _, .empty => 0
  | T, .cut x _ _ _ _ left right =>
      (descend T x).2.length + left.rotations + right.rotations

def rows : {T : Tree} → CompletePlan T → List Row
  | _, .empty => []
  | T, .cut x _ _ _ _ left right => ⟨T, x⟩ :: (left.rows ++ right.rows)

theorem query_keys {T : Tree} (plan : CompletePlan T) :
    plan.queryTree.toKeyList = T.toKeyList := by
  induction plan with
  | empty => rfl
  | @cut T x l r present result left right ihl ihr =>
    have keys := toKeyList_splay T x
    rw [result] at keys
    simpa only [queryTree, toKeyList, ihl, ihr] using keys

theorem query_bst {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    plan.queryTree.IsBST := by
  rw [IsBST_iff_toKeyList_sorted, plan.query_keys]
  exact (IsBST_iff_toKeyList_sorted T).1 bst

theorem query_size {T : Tree} (plan : CompletePlan T) :
    plan.queryTree.num_nodes = T.num_nodes := by
  simp only [num_nodes_eq_length_toKeyList, plan.query_keys]

theorem length {T : Tree} (plan : CompletePlan T) : plan.rows.length = T.num_nodes := by
  have byQuery : plan.rows.length = plan.queryTree.toKeyList.length := by
    induction plan with
    | empty => rfl
    | cut x l r present result left right ihl ihr =>
      simp only [rows, queryTree, toKeyList, List.length_cons, List.length_append,
        List.length_nil, ihl, ihr]
      omega
  simpa only [plan.query_keys, ←num_nodes_eq_length_toKeyList] using byQuery

theorem physical {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    ∀ row ∈ plan.rows, row.tree.IsBST ∧ row.source ∈ row.tree := by
  induction plan with
  | empty => simp [rows]
  | @cut T x l r present result left right ihl ihr =>
    have after := IsBST_splay T x bst
    rw [result] at after
    intro row member
    simp only [rows, List.mem_cons, List.mem_append] at member
    rcases member with here | fromLeft | fromRight
    · subst row
      exact ⟨bst, present⟩
    · exact ihl (IsBST_left_of_IsBST after) row fromLeft
    · exact ihr (IsBST_right_of_IsBST after) row fromRight

theorem visits {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    (plan.rows.map (fun row => row.hits.card)).sum = plan.rotations + T.num_nodes := by
  induction plan with
  | empty => rfl
  | @cut T x l r present result left right ihl ihr =>
    have after := IsBST_splay T x bst
    rw [result] at after
    have lc := ihl (IsBST_left_of_IsBST after)
    have rc := ihr (IsBST_right_of_IsBST after)
    have unique := List.toFinset_card_of_nodup (visited_nodup x bst)
    have size := congrArg List.length (visited_native bst present)
    simp only [List.length_append, List.length_reverse, List.length_map,
      List.length_singleton] at size
    have keys := congrArg List.length (toKeyList_splay T x)
    rw [result] at keys
    simp only [toKeyList, List.length_append, List.length_singleton,
      ←num_nodes_eq_length_toKeyList] at keys
    simp only [rows, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Row.hits, rotations] at lc rc ⊢
    omega

/-- Root-first completion performs no rotations. -/
def roots : (T : Tree) → CompletePlan T
  | .nil => .empty
  | .node x l r => .cut x l r (.here) (by simp [splay, descend_node_eq, splayUp])
      (roots l) (roots r)

theorem roots_rotations (T : Tree) : (roots T).rotations = 0 := by
  induction T with
  | nil => rfl
  | node x l r ihl ihr => simp [roots, rotations, descend_node_eq, ihl, ihr]

end CompletePlan

theorem treeBill_complete {T Q : Tree} {m a : Nat}
    (bill : TraversalReview.SplaySplit.TreeBill T Q m a) :
    ∃ plan : CompletePlan T, plan.rotations = a := by
  induction bill with
  | stop T => exact ⟨CompletePlan.roots T, CompletePlan.roots_rotations T⟩
  | @cut T l r L R x m₁ m₂ a₁ a₂ present result left right ihl ihr =>
    obtain ⟨pl, lc⟩ := ihl
    obtain ⟨pr, rc⟩ := ihr
    exact ⟨.cut x l r present result pl pr, by simp only [CompletePlan.rotations, lc, rc]⟩

theorem treeBill_count {T Q : Tree} {m a : Nat}
    (bill : TraversalReview.SplaySplit.TreeBill T Q m a) : m ≤ T.num_nodes := by
  induction bill with
  | stop => exact Nat.zero_le _
  | @cut T l r L R x m₁ m₂ a₁ a₂ present result left right ihl ihr =>
    have keys := congrArg List.length (toKeyList_splay T x)
    rw [result] at keys
    simp only [toKeyList, List.length_append, List.length_singleton,
      ←num_nodes_eq_length_toKeyList] at keys
    omega

/-- Every arbitrary-interleaving prefix has a full recursive representative
with exactly the same rotations and at least as many visits. -/
theorem complete_actual {T : Tree} {h : Date.Height} {t m a z : Nat}
    (native : TraversalReview.SplaySplit.Run t [(T, h)] m a z) (bst : T.IsBST) :
    ∃ plan : CompletePlan T, plan.queryTree.IsBST ∧
      plan.queryTree.toKeyList = T.toKeyList ∧ plan.rotations = a ∧
      a + m ≤ (plan.rows.map (fun row => row.hits.card)).sum := by
  obtain ⟨Q, bill⟩ := native.canonical
  obtain ⟨plan, cost⟩ := treeBill_complete bill
  exact ⟨plan, plan.query_bst bst, plan.query_keys, cost, by
    rw [plan.visits bst, cost]
    exact Nat.add_le_add_left (treeBill_count bill) a⟩

end
end SplaySplit
#print axioms SplaySplit.CompletePlan.query_keys
#print axioms SplaySplit.complete_actual
