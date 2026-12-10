import TraversalOrdinal.PartialGreedy
import Geometry.PartialGreedyShape

/-! The preorder is issued by a second public binary search tree on any
subset of the initial dictionary ranks, numbered from zero in key order. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.Fringe DequeHeights DequeGeometry DequePathSearch SplayTree
open SplayPath BinaryTree

def partialForks : BinaryTree Nat → Nat
  | .nil => 0
  | .node _ l r => (if 0<l.num_nodes ∧ 0<r.num_nodes then 1 else 0)+partialForks l+partialForks r

@[simp] theorem sourceSize (Q : BinaryTree Nat) (stamp : Nat→Int) (preferred : Nat→Bool) :
    (Cut.queryShape stamp preferred Q).size=Q.num_nodes := by
  induction Q <;> simp_all [Cut.queryShape,DequeSplit.Tree.size,BinaryTree.num_nodes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

@[simp] theorem sourceForks (Q : BinaryTree Nat) (stamp : Nat→Int) (preferred : Nat→Bool) :
    (Cut.queryShape stamp preferred Q).branchCount=partialForks Q := by
  induction Q <;> simp_all [Cut.queryShape,DequeSplit.Tree.branchCount,partialForks]

theorem ordinary_partial_preorder (start : SearchTree) (ordered : start.Ordered) (Q : BinaryTree Nat)
    (ordQ : Q.IsBST) (range : ∀x∈Q.toKeyList,x<start.inorder.length) :
    ∃G c,∃ps : List (Nat×Int),SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (preorder Q) c ∧
      (∀j,start.height ≤ j → j ≤ start.height+Q.num_nodes → Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      (c≤19*start.inorder.length+2*Q.num_nodes+6*partialDiagonalPrice (partialForks Q) Q.num_nodes ∧
        ∀j,c≤19*start.inorder.length+2*Q.num_nodes+6*partialLevelPrice j (partialForks Q) Q.num_nodes) ∧
      ∀j z,(j,z)∈ps ↔ start.height ≤ j ∧ j < start.height+Q.num_nodes ∧ G.mark z j := by
  obtain ⟨F,dim,high,word⟩:=Cut.realize_partial_preorder Q start.inorder.length ordQ range (fun _=>0) (fun _=>false)
  simpa only [word,dim,high,sourceSize,sourceForks] using genuine_partial start ordered F dim.symm

#print axioms ordinary_partial_preorder
end DequeTraversal.DiagonalPrune.MWYZ
