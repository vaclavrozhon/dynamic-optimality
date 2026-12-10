import AlgoLib.DataStructures.SplayTree.Complexity

/-! Independent, clock-free specification of budgeted single rotations.
Only the pinned external BST library is imported. Frames are those of the
actual initial search, deepest first. A double uses the textbook primitive
rotations; a single brings the source above its parent. A single is charged
exactly when another original ancestor remains. Both actual daughters are
retained after deleting the source. Forest selection and stopping are free.
The public endpoint here is for Nat keys; no restriction on the initial BST
shape or on the order of present-key requests is imposed. -/
namespace TraversalReview
open BinaryTree SplayTree

def singleUp {α : Type} (c : BinaryTree α) (f : Frame α) : BinaryTree α :=
  f.dir.bringUp (f.attach c)

def doubleUp {α : Type} (c : BinaryTree α) (f g : Frame α) : BinaryTree α :=
  let whole := g.attach (f.attach c)
  if f.dir = g.dir then g.dir.bringUp (g.dir.bringUp whole)
  else g.dir.bringUp (applyChild g.dir f.dir.bringUp whole)

/-- Process consecutive original frames, using one or two at a time.
The last index is the number of nonterminal single rotations. -/
inductive BudgetedUp {α : Type} :
    List (Frame α) → BinaryTree α → BinaryTree α → Nat → Prop where
  | done (c : BinaryTree α) : BudgetedUp [] c c 0
  | single {f : Frame α} {fs : List (Frame α)} {c result : BinaryTree α} {R : Nat}
      (next : BudgetedUp fs (singleUp c f) result R) :
      BudgetedUp (f :: fs) c result ((if fs.isEmpty then 0 else 1) + R)
  | double {f g : Frame α} {fs : List (Frame α)} {c result : BinaryTree α} {R : Nat}
      (next : BudgetedUp fs (doubleUp c f g) result R) :
      BudgetedUp (f :: g :: fs) c result R

inductive PerturbedSplitRun {α : Type} [LinearOrder α] :
    List (BinaryTree α) → Nat → Nat → Nat → Prop where
  | stop (forest : List (BinaryTree α)) : PerturbedSplitRun forest 0 0 0
  | split {forest rest : List (BinaryTree α)} {T l r : BinaryTree α}
      {x : α} {m rotations rowExtra remainingExtra : Nat}
      (choose : forest.Perm (T :: rest)) (present : x ∈ T)
      (row : BudgetedUp (descend T x).2 (descend T x).1 (.node x l r) rowExtra)
      (next : PerturbedSplitRun (l :: r :: rest) m rotations remainingExtra) :
      PerturbedSplitRun forest (m + 1) ((descend T x).2.length + rotations)
        (rowExtra + remainingExtra)

def PerturbedSplitBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (T : BinaryTree Nat), T.IsBST →
    ∀ {m rotations R : Nat}, PerturbedSplitRun [T] m rotations R →
      rotations + m ≤ C * (T.num_nodes + R)

end TraversalReview
