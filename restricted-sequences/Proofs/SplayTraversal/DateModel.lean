import SplayTraversal.Retirement

/-! The literal time on a physical Splay vertex is its last successful
search-path visit, starting at the negative depth in the supplied BST. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

abbrev Height := Nat → Int

def initial (T : BinaryTree Nat) : Height := fun y => -(Int.ofNat (descend T y).2.length)

def paint (h : Height) (t : Int) (T : BinaryTree Nat) (x : Nat) : Height :=
  fun y => if y∈visited T x then t else h y

def Heap (h : Height) : BinaryTree Nat → Prop
  | .nil => True
  | .node y l r => (∀z∈l,h z≤h y) ∧ (∀z∈r,h z≤h y) ∧ Heap h l ∧ Heap h r

def Cold (h : Height) (v : Int) (T : BinaryTree Nat) := ∀z∈T,h z<v

def Firm (h : Height) (T : BinaryTree Nat) (y : Nat) : Prop :=
  ∃l r, WholeSubtree (.node y l r) T ∧ Cold h (h y) l ∧ Cold h (h y) r

def Strict (h : Height) (T : BinaryTree Nat) (x y : Nat) : Prop :=
  y∈T ∧ ∀z∈T,z≠y → min x y ≤ z → z ≤ max x y → h z<h y

/-- Absolute positive row clocks stamp all and only the original physical visits. -/
def runFrom (t : Nat) (T : BinaryTree Nat) (h : Height) : List Nat → BinaryTree Nat × Height
  | [] => (T,h)
  | x::xs => runFrom (t+1) (splay T x) (paint h (Int.ofNat t) T x) xs

def history (T : BinaryTree Nat) (w : List Nat) := runFrom 1 T (initial T) w

end SplayTraversal.Physical.Date
