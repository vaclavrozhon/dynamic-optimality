import TraversalPublic.PreorderSpec

/-! Executable geometric Greedy. A point is recorded by its row number and key.
Each row tests visibility using the profile from before that request. -/
namespace TraversalReview
namespace Greedy

def height : BinaryTree Int → Nat
  | .nil => 0
  | .node _ l r => max (height l) (height r) + 1

def depth : BinaryTree Int → Int → Nat
  | .nil, _ => 0
  | .node a l r, x =>
    if x = a then 0 else if x < a then depth l x + 1 else depth r x + 1

/-- Only keys whose old heights are strictly below the candidate may intervene. -/
def visible (keys : List Int) (h : Int → Int) (x y : Int) : Bool :=
  keys.all fun z =>
    decide (z = y ∨ z < min x y ∨ max x y < z ∨ h z < h y)

def row (keys : List Int) (h : Int → Int) (x : Int) : List Int :=
  keys.filter (visible keys h x)

/-- Evaluate the first `i` requests. All points of a row get the same fresh height. -/
def scan (keys : List Int) (initial : Int → Int) (base : Nat) (requests : List Int) :
    Nat → (Int → Int) × List (Nat × Int)
  | 0 => (initial, [])
  | i + 1 =>
    let previous := scan keys initial base requests i
    let selected := row keys previous.1 (requests[i]?.getD 0)
    let next := fun y => if selected.contains y then ((base+i+1 : Nat) : Int) else previous.1 y
    (next, previous.2 ++ selected.map (fun y => (base+i,y)))

def points (initial : BinaryTree Int) (requests : List Int) : List (Nat × Int) :=
  let s := height initial
  (scan initial.toKeyList (fun y => (s : Int) - depth initial y) s requests requests.length).2

def cost (P Q : BinaryTree Int) : Nat := (points P (preorder Q)).length

/-- Size of the union of ordinary initial BST search paths to the requested keys. -/
def supportSize : BinaryTree Int → List Int → Nat
  | .nil, _ => 0
  | .node key l r, xs => if xs.isEmpty then 0 else
      1 + supportSize l (xs.filter (fun x => x < key)) +
          supportSize r (xs.filter (fun x => key < x))

end Greedy

def GreedyTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ P Q : BinaryTree Int,
    P.IsBST → Q.IsBST → SameKeys P Q →
    P.num_nodes ≤ Greedy.cost P Q ∧ Greedy.cost P Q ≤ C * P.num_nodes

def SparseGreedyTraversalBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ P Q : BinaryTree Int,
    P.IsBST → Q.IsBST → (∀ x, x ∈ Q → x ∈ P) →
    let k := Greedy.supportSize P (preorder Q)
    k ≤ Greedy.cost P Q ∧ Greedy.cost P Q ≤ C * k

end TraversalReview
