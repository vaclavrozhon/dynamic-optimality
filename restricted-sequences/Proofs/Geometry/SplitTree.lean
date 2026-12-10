import Geometry.PathSearch

/-! Literal Greedy splitting on a binary search tree. Timestamps can be
chosen by any linear extension of the ancestry order. A preferred child is
marked independently at every vertex. -/
namespace DequeSplit
open DequeHeights

inductive Tree where
  | nil
  | node (left : Tree) (stamp : Int) (preferRight : Bool) (right : Tree)
  deriving Repr

namespace Tree

def size : Tree → Nat
  | .nil => 0
  | .node l _ _ r => l.size + 1 + r.size

def times : Tree → List Int
  | .nil => []
  | .node l s _ r => s :: (l.times ++ r.times)

def ordered : Tree → Prop
  | .nil => True
  | .node l s _ r => (∀ t ∈ l.times ++ r.times, s < t) ∧ l.ordered ∧ r.ordered

def Fresh (T : Tree) (xs : List Int) : Prop := ∀ t ∈ T.times, ∀ v ∈ xs, v < t

def lightMass : Tree → Nat
  | .nil => 0
  | .node l _ p r => (if p then l.size else r.size) + l.lightMass + r.lightMass

def bill (T : Tree) := T.size + T.lightMass

def strahler : Tree → Nat
  | .nil => 0
  | .node l _ _ r => if l.strahler = r.strahler then l.strahler+1 else max l.strahler r.strahler

def cost : Tree → List Int → Nat
  | .nil, _ => 0
  | .node l s _ r, xs =>
    let x := (xs.drop l.size).headD 0
    let ls := (scanFrom s x (xs.take l.size).reverse).reverse
    let rs := scanFrom s x (xs.drop (l.size + 1))
    1 + ls.count s + rs.count s + l.cost ls + r.cost rs

theorem cost_split (l r : Tree) (s : Int) (dir : Bool) (L R : List Int) (x : Int)
    (n : L.length=l.size) :
    (node l s dir r).cost (L ++ x :: R) =
      let ls := (scanFrom s x L.reverse).reverse
      let rs := scanFrom s x R
      1 + ls.count s + rs.count s + l.cost ls + r.cost rs := by
  simp [cost,←n]

end Tree
end DequeSplit
