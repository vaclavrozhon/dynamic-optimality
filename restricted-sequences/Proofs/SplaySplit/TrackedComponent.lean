import SplaySplit.DatedAppend
import SplaySplit.UnseenPotential
import TraversalPublic.SplaySplitRecords

/-! A genuine active component carries its ancestral physical lineage.
Erasing that lineage leaves exactly the component and clock used by the
independently defined chronological split execution. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

structure Component where
  steps : Nat
  past : DatedBranch steps

namespace Component

def tree (c : Component) := c.past.tree (Fin.last c.steps)
def clock (c : Component) := c.past.clock (Fin.last c.steps)
def flag (c : Component) := c.past.flag (Fin.last c.steps)
def erase (c : Component) : TraversalReview.SplaySplit.Component := (c.tree, c.clock)

def root (P : BinaryTree Nat) (bst : P.IsBST) : Component := ⟨0, DatedBranch.root P bst⟩

theorem bst (c : Component) : c.tree.IsBST := c.past.bst (Fin.last c.steps)
theorem valid (c : Component) : Date.Valid c.clock c.tree := c.past.valid (Fin.last c.steps)

def cut (c : Component) (right : Bool) (x date : Nat) (l r : BinaryTree Nat)
    (positive : 0 < date) (fresh : Date.Cold c.clock (date : Int) c.tree)
    (has : x ∈ c.tree) (shape : splay c.tree x = .node x l r) : Component :=
  ⟨c.steps + 1, c.past.snoc x date (if right then r else l) positive fresh has
    ⟨l, r, shape, by cases right <;> simp⟩⟩

@[simp] theorem cut_tree (c : Component) (right : Bool) (x date : Nat) (l r : BinaryTree Nat)
    (positive fresh has shape) :
    (c.cut right x date l r positive fresh has shape).tree = if right then r else l := by
  simp only [cut, tree, DatedBranch.snoc, BranchTrace.snoc, Fin.lastCases_last]

@[simp] theorem cut_clock (c : Component) (right : Bool) (x date : Nat) (l r : BinaryTree Nat)
    (positive fresh has shape) :
    (c.cut right x date l r positive fresh has shape).clock = Date.paint c.clock (date : Int) c.tree x := by
  simp only [cut, clock, tree, DatedBranch.snoc, Fin.lastCases_last]

@[simp] theorem cut_flag (c : Component) (right : Bool) (x date : Nat) (l r : BinaryTree Nat)
    (positive fresh has shape) :
    (c.cut right x date l r positive fresh has shape).flag =
      paintFlag c.flag c.tree x := by
  simp only [cut, flag, tree, DatedBranch.snoc, Fin.lastCases_last, DatedBranch.nextFlag]
  rfl

theorem cut_cold (c : Component) (right : Bool) (x date : Nat) (l r : BinaryTree Nat)
    (positive fresh has shape) :
    Date.Cold (c.cut right x date l r positive fresh has shape).clock ((date + 1 : Nat) : Int)
      (c.cut right x date l r positive fresh has shape).tree := by
  rw [c.cut_tree, c.cut_clock]
  have cold := Date.next_fresh x fresh
  rw [shape] at cold
  cases right
  · exact fun y ym => cold y (.left ym)
  · exact fun y ym => cold y (.right ym)

def lossHits (c : Component) (x : Nat) : Finset Nat :=
  lossVisits c.tree c.flag x

theorem row_marks (c : Component) (x date : Nat) (l r : BinaryTree Nat)
    (positive : 0 < date) (fresh : Date.Cold c.clock (date : Int) c.tree)
    (has : x ∈ c.tree) (shape : splay c.tree x = .node x l r) :
    (Date.marks c.clock c.tree x).card ≤ (firstHits c.tree c.clock x).card + 4 + (c.lossHits x).card := by
  have raw := (c.cut false x date l r positive fresh has shape).past.row_marks (Fin.last c.steps)
  simpa only [cut, DatedBranch.snoc, BranchTrace.snoc, Fin.lastCases_castSucc, Fin.lastCases_last,
    DatedBranch.firstAt, DatedBranch.losersAt, tree, clock, flag, lossHits] using raw

end Component
end
end SplaySplit
#print axioms SplaySplit.Component.cut
#print axioms SplaySplit.Component.row_marks
