import AlgoLib.DataStructures.SplayTree.Complexity

/-! Independent statement of the ordinary Splay split conjecture.
The only imported algorithm is the pinned library's textbook bottom-up
Splay. A split splays a present key, removes it, and retains both actual
children. Any active component may be selected at the next operation.
The cost is the number of rotations plus one unit per operation. -/
namespace TraversalReview
open BinaryTree SplayTree

inductive OrdinarySplitRun {α : Type} [LinearOrder α] :
    List (BinaryTree α) → Nat → Nat → Prop where
  | stop (forest : List (BinaryTree α)) : OrdinarySplitRun forest 0 0
  | split {forest rest : List (BinaryTree α)} {T l r : BinaryTree α}
      {x : α} {m rotations : Nat}
      (choose : forest.Perm (T :: rest)) (present : x ∈ T)
      (result : splay T x = .node x l r)
      (next : OrdinarySplitRun (l :: r :: rest) m rotations) :
      OrdinarySplitRun forest (m + 1) ((descend T x).2.length + rotations)

def SplaySplitBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (T : BinaryTree α),
    T.IsBST → ∀ {m rotations : Nat}, OrdinarySplitRun [T] m rotations →
      rotations + m ≤ C * T.num_nodes

end TraversalReview
