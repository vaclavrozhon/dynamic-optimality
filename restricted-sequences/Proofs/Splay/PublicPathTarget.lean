module
public import AlgoLib.DataStructures.SplayTree.Correctness

/-! The fixed-dictionary PATH conjecture of Chalermsook, Goswami, Kozma,
Mehlhorn and Saranurak, Appendix G.5, Conjecture 5. The search tree that
serves the requests and the path-shaped BST specifying the preorder are
independent. The alphabetical order and all initial shapes are arbitrary. -/
@[expose] public section
namespace SplayPath
open BinaryTree SplayTree
variable {α : Type}

/-- A rooted path has at most one nonempty child at every node. -/
inductive PathShape : BinaryTree α → Prop
  | empty : PathShape .nil
  | left (key : α) {sub} : PathShape sub → PathShape (.node key sub .nil)
  | right (key : α) {sub} : PathShape sub → PathShape (.node key .nil sub)

/-- The original root, left subtree, right subtree preorder. -/
def preorder : BinaryTree α → List α
  | .nil => []
  | .node k l r => k :: (preorder l ++ preorder r)

/-- Rotations in the actual bottom-up splay of each requested key. -/
def RotationCost [LinearOrder α] : BinaryTree α → List α → Nat
  | _, [] => 0
  | t, x::xs => (descend t x).2.length + RotationCost (splay t x) xs

/-- Actual nodes visited, including the requested node of every search. -/
def VisitCost [LinearOrder α] : BinaryTree α → List α → Nat
  | _, [] => 0
  | t, x::xs => (descend t x).2.length + 1 + VisitCost (splay t x) xs

theorem visit_eq [LinearOrder α] (t : BinaryTree α) (xs : List α) :
    VisitCost t xs = RotationCost t xs + xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp [VisitCost,RotationCost,ih];omega

/-- One absolute positive coefficient for all key orders, initial BSTs,
and rooted-path BSTs on those same keys. -/
def PathBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (initial path : BinaryTree α),
    initial.IsBST → path.IsBST → initial.toKeyList = path.toKeyList → PathShape path →
    VisitCost initial (preorder path) ≤ C * initial.num_nodes

/-- Same original successful searches, counted by rotations. -/
def RotationBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ {α : Type} [LinearOrder α] (initial path : BinaryTree α),
    initial.IsBST → path.IsBST → initial.toKeyList = path.toKeyList → PathShape path →
    RotationCost initial (preorder path) ≤ C * initial.num_nodes

end SplayPath
