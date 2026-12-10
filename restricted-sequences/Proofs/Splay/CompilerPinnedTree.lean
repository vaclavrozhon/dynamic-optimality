import Splay.CompilerHistory
import Splay.CompilerPinnedPopAux
import Splay.PinnedShape

/-! The literal three-way bridge between the pinned cascade, the native
binary tree, and the chronological ordered-forest rotation pairs. -/
namespace DequeSplay.RightCompiler.Pinned

open SplayTree BinaryTree
open DequeSplay

theorem tree_inorder (t : BinaryTree Nat) : (tree t).inorder=t.toKeyList := by
  induction t <;> simp_all [tree,Tree.inorder,BinaryTree.toKeyList,List.append_assoc]

theorem tree_min (t : BinaryTree Nat) : (tree t).minKey=t.minKey? := by
  induction t with
  | nil => simp [tree,Tree.minKey,BinaryTree.minKey?]
  | node x l r ih _ =>
    cases l with
    | nil => simp [tree,Tree.minKey,BinaryTree.minKey?]
    | node y a b =>
      simp only [tree,Tree.minKey] at ih ⊢
      rw [ih]
      cases h : (BinaryTree.node y a b).minKey? with
      | none => exact False.elim (by simpa using (PinnedSpine.min_nil _).mp h)
      | some m => rw [BinaryTree.minKey?,h]

private theorem tree_roots (t : BinaryTree Nat) : (Forest.encode (tree t)).roots=leftSpine t := by
  induction t <;> simp_all [tree,Forest.encode,Forest.one,Forest.roots,leftSpine]

private theorem links (s : Forest) : s.links=adjacentPairs s.roots := by
  induction s using Forest.pairOff.induct <;> simp_all [Forest.links,Forest.roots,adjacentPairs]

theorem pairs (t : BinaryTree Nat) (x : Nat) :
    (popCascadePairs t).length=Op.nativePairs (tree t) (.pop x) := by
  rw [popCascadePairs,←tree_roots]
  unfold Op.nativePairs
  cases Forest.encode (tree t) with
  | nil => rfl
  | cons z kids rest => simp [Forest.roots,links]

private def frame (p : Nat × BinaryTree Nat) : Nat × DequeSplay.Tree := (p.1, tree p.2)

private theorem tree_descend (t : BinaryTree Nat) (l : List (Nat×BinaryTree Nat)) :
    (tree t).descend (l.map frame) =
    (tree (PinnedSpine.descend t l).1,(PinnedSpine.descend t l).2.map frame) := by
  induction t generalizing l with
  | nil => simp [tree,Tree.descend,PinnedSpine.descend]
  | node x a b ih _ =>
    cases a with
    | nil => simp [tree,Tree.descend,PinnedSpine.descend]
    | node y L R => simpa [tree,Tree.descend,PinnedSpine.descend,frame] using ih ((x,b)::l)

private theorem tree_reassemble (t : BinaryTree Nat) (l : List (Nat×BinaryTree Nat)) :
    tree (PinnedSpine.reassemble t l)=(tree t).reassemble (l.map frame) := by
  match l with
  | [] => rfl
  | [(x,X)] => rfl
  | (x,X)::(y,Y)::rest => exact tree_reassemble (.node x t (.node y X Y)) rest

theorem tree_pop (t : BinaryTree Nat) (valid : t.IsBST) :
    tree (popCascade t)=(tree t).pop := by
  rw [PinnedSpine.pop t valid, tree_reassemble]
  unfold Tree.pop
  simpa using congrArg (fun a : DequeSplay.Tree×List (Nat×DequeSplay.Tree) =>
    a.1.reassemble a.2) (tree_descend t []).symm

end DequeSplay.RightCompiler.Pinned
