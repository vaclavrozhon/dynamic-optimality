import SplaySplit.PerturbedContactLog
import SplaySplit.PerturbedRecords

/-! A full recursive split plan stores the literal physical state at every
request-tree vertex. Every finite chronological prefix can be completed
without additional rotations by splitting the current roots of unfinished
components. This gives a full query BST without changing its rotation bill.
No ordinary fixed-dictionary access history is substituted for these states. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

/-- One literal row: no implicit ordinary after-tree is permitted. -/
structure NativeStep (T : Tree) (x : Nat) (l r : Tree) where
  packing : Packing Nat
  path : packing.frames = (descend T x).2
  result : packing.finish T x = .node x l r

inductive CompletePlan : Tree → Type where
  | empty : CompletePlan .nil
  | cut {T : Tree} (x : Nat) (l r : Tree) (present : x ∈ T)
      (native : NativeStep T x l r)
      (left : CompletePlan l) (right : CompletePlan r) : CompletePlan T

namespace CompletePlan

def queryTree : {T : Tree} → CompletePlan T → Tree
  | _, .empty => .nil
  | _, .cut x _ _ _ native left right => .node x left.queryTree right.queryTree

def rotations : {T : Tree} → CompletePlan T → Nat
  | _, .empty => 0
  | T, .cut x _ _ _ native left right =>
      native.packing.frames.length + left.rotations + right.rotations

def rows : {T : Tree} → CompletePlan T → List Row
  | _, .empty => []
  | T, .cut x _ _ _ native left right => ⟨T, x, native.packing⟩ :: (left.rows ++ right.rows)

theorem query_keys {T : Tree} (plan : CompletePlan T) :
    plan.queryTree.toKeyList = T.toKeyList := by
  induction plan with
  | empty => rfl
  | @cut T x l r present native left right ihl ihr =>
    have keys := native.packing.finish_keys native.path
    rw [native.result] at keys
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
    | cut x l r present native left right ihl ihr =>
      simp only [rows, queryTree, toKeyList, List.length_cons, List.length_append,
        List.length_nil, ihl, ihr]
      omega
  simpa only [plan.query_keys, ←num_nodes_eq_length_toKeyList] using byQuery

theorem physical {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    ∀ row ∈ plan.rows, row.tree.IsBST ∧ row.source ∈ row.tree := by
  induction plan with
  | empty => simp [rows]
  | @cut T x l r present native left right ihl ihr =>
    have after := native.packing.finish_bst native.path bst
    rw [native.result] at after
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
  | @cut T x l r present native left right ihl ihr =>
    have after := native.packing.finish_bst native.path bst
    rw [native.result] at after
    have lc := ihl (IsBST_left_of_IsBST after)
    have rc := ihr (IsBST_right_of_IsBST after)
    have unique := List.toFinset_card_of_nodup (visited_nodup x bst)
    have size := congrArg List.length (visited_native bst present)
    simp only [List.length_append, List.length_reverse, List.length_map,
      List.length_singleton] at size
    rw [←native.path] at size
    have keys := congrArg List.length (native.packing.finish_keys native.path)
    rw [native.result] at keys
    simp only [toKeyList, List.length_append, List.length_singleton,
      ←num_nodes_eq_length_toKeyList] at keys
    simp only [rows, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Row.hits, rotations] at lc rc ⊢
    omega

/-- Root-first completion performs no rotations. -/
def roots : (T : Tree) → CompletePlan T
  | .nil => .empty
  | .node x l r => .cut x l r (.here)
      ⟨.done,by simp [Packing.frames,descend_node_eq],by simp [Packing.finish,Packing.run,descend_node_eq]⟩
      (roots l) (roots r)

theorem roots_rotations (T : Tree) : (roots T).rotations = 0 := by
  induction T with
  | nil => rfl
  | node x l r ihl ihr => simp [roots, rotations, Packing.frames, ihl, ihr]

def extra : {T : Tree} → CompletePlan T → Nat
  | _, .empty => 0
  | _, .cut _ _ _ _ native left right => native.packing.extra + left.extra + right.extra

theorem roots_extra (T : Tree) : (roots T).extra = 0 := by
  induction T with
  | nil => rfl
  | node x l r ihl ihr => simp [roots,extra,Packing.extra,Packing.extraKeys,ihl,ihr]

theorem path_valid {T : Tree} (plan : CompletePlan T) :
    ∀ row ∈ plan.rows, row.packing.frames = (descend row.tree row.source).2 := by
  induction plan with
  | empty => simp [rows]
  | @cut T x l r present native left right ihl ihr =>
    intro row member
    simp only [rows,List.mem_cons,List.mem_append] at member
    rcases member with here | fromLeft | fromRight
    · subst row; exact native.path
    · exact ihl row fromLeft
    · exact ihr row fromRight

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.query_keys
#print axioms SplaySplit.Perturbed.CompletePlan.visits
#print axioms SplaySplit.Perturbed.CompletePlan.path_valid

