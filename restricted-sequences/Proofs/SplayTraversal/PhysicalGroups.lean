module
public import AlgoLib.DataStructures.SplayTree.Correctness
public import Mathlib.Tactic

/-! Exact after-tree of both sides of an ordinary successful bottom-up Splay
search. The two lists keep the actual pairing parity of the full path. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree
variable {α : Type}

inductive Group (α : Type) where
  | single (key : α) (off : BinaryTree α)
  | paired (inner : α) (nearOff : BinaryTree α) (outer : α) (farOff : BinaryTree α)

/-- L records a descent to the left, hence a key on the right of the query.
R names the reflected case. -/
def oriented (d : Dir) (k : α) (inside outside : BinaryTree α) : BinaryTree α :=
  match d with
  | .L => .node k inside outside
  | .R => .node k outside inside

def place (d : Dir) (t : BinaryTree α) : Group α → BinaryTree α
  | .single k off => oriented d k t off
  | .paired a u b v => oriented d a t (oriented d b u v)

def markSingle (d : Dir) (f : Frame α) : List (Group α) :=
  if d=f.dir then [.single f.key f.sibling] else []

def markPair (d : Dir) (f g : Frame α) : List (Group α) :=
  if d=f.dir ∧ d=g.dir then [.paired f.key f.sibling g.key g.sibling]
  else markSingle d f ++ markSingle d g

def groups (d : Dir) : List (Frame α) → List (Group α)
  | [] => []
  | [f] => markSingle d f
  | f::g::fs => markPair d f g ++ groups d fs

def assemble (d : Dir) (base : BinaryTree α) (fs : List (Frame α)) : BinaryTree α :=
  (groups d fs).foldl (place d) base

theorem splayUp_groups (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    splayUp (.node x l r) fs=.node x (assemble .R l fs) (assemble .L r fs) := by
  induction fs using List.twoStepInduction generalizing l r with
  | nil => rfl
  | singleton f =>
    rcases f with ⟨d,a,u⟩
    cases d <;> rfl
  | cons_cons f g fs ih =>
    rcases f with ⟨d,a,u⟩
    rcases g with ⟨e,b,v⟩
    cases d <;> cases e <;> exact ih _ _

def nearContour (d : Dir) : BinaryTree α → List α
  | .nil => []
  | .node k l r => k::(match d with | .L => nearContour .L l | .R => nearContour .R r)

def Group.winner : Group α → α
  | .single k _ => k
  | .paired k _ _ _ => k

@[simp] theorem contour_place (d : Dir) (t : BinaryTree α) (g : Group α) :
    nearContour d (place d t g)=g.winner::nearContour d t := by
  cases d <;> cases g <;> rfl

theorem contour_fold (d : Dir) (t : BinaryTree α) (gs : List (Group α)) :
    nearContour d (gs.foldl (place d) t)=(gs.map Group.winner).reverse++nearContour d t := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => simp [ih,List.append_assoc]

theorem ordinary_groups [LinearOrder α] (t : BinaryTree α) (x : α) (bst : t.IsBST)
    (has : x∈t) :
    ∃l r, (descend t x).1=.node x l r ∧
      splay t x=.node x (assemble .R l (descend t x).2) (assemble .L r (descend t x).2) := by
  obtain ⟨l,r,atX⟩:=descend_contains' t x bst has
  refine ⟨l,r,atX,?_⟩
  rcases h : descend t x with ⟨c,fs⟩
  rw [h] at atX
  change c=.node x l r at atX
  subst c
  simp [splay,h,splayUp_groups]

#print axioms ordinary_groups
#print axioms contour_fold
end SplayTraversal.Physical
