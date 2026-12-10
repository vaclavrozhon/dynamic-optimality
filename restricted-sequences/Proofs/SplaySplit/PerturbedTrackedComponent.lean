import SplaySplit.PerturbedAppend
import SplaySplit.PerturbedUnseen
import SplaySplit.PerturbedRecords

/-! An active perturbed split component with its actual ancestral lineage.
Erasing only the lineage gives the operational tree and clock. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

structure TrackedComponent where
  steps : Nat
  past : DatedBranch steps

namespace TrackedComponent

def tree (c : TrackedComponent) := c.past.tree (Fin.last c.steps)
def clock (c : TrackedComponent) := c.past.clock (Fin.last c.steps)
def flag (c : TrackedComponent) := c.past.flag (Fin.last c.steps)
def erase (c : TrackedComponent) : Component := (c.tree,c.clock)

def root (P : BinaryTree Nat) (bst : P.IsBST) : TrackedComponent := ⟨0,DatedBranch.root P bst⟩

theorem bst (c : TrackedComponent) : c.tree.IsBST := c.past.bst (Fin.last c.steps)
theorem valid (c : TrackedComponent) : Date.Valid c.clock c.tree := c.past.valid (Fin.last c.steps)

def cut (c : TrackedComponent) (right : Bool) (x date : Nat) (p : Packing Nat) (l r : BinaryTree Nat)
    (positive : 0 < date) (fresh : Date.Cold c.clock (date : Int) c.tree)
    (has : x ∈ c.tree) (path : p.frames = (descend c.tree x).2)
    (shape : p.finish c.tree x = .node x l r) : TrackedComponent :=
  ⟨c.steps+1,c.past.snoc x date p (if right then r else l) positive fresh has path
    ⟨l,r,shape,by cases right <;> simp⟩⟩

@[simp] theorem cut_tree (c : TrackedComponent) (right : Bool) (x date : Nat) (p : Packing Nat)
    (l r : BinaryTree Nat) (positive fresh has path shape) :
    (c.cut right x date p l r positive fresh has path shape).tree = if right then r else l := by
  simp only [cut,tree,DatedBranch.snoc,BranchTrace.snoc,Fin.lastCases_last]

@[simp] theorem cut_clock (c : TrackedComponent) (right : Bool) (x date : Nat) (p : Packing Nat)
    (l r : BinaryTree Nat) (positive fresh has path shape) :
    (c.cut right x date p l r positive fresh has path shape).clock =
      Date.paint c.clock (date : Int) c.tree x := by
  simp only [cut,clock,tree,DatedBranch.snoc,Fin.lastCases_last]

@[simp] theorem cut_flag (c : TrackedComponent) (right : Bool) (x date : Nat) (p : Packing Nat)
    (l r : BinaryTree Nat) (positive fresh has path shape) :
    (c.cut right x date p l r positive fresh has path shape).flag = paintFlag c.flag p c.tree x := by
  simp only [cut,flag,tree,DatedBranch.snoc,Fin.lastCases_last,DatedBranch.nextFlag]
  rfl

theorem cut_cold (c : TrackedComponent) (right : Bool) (x date : Nat) (p : Packing Nat)
    (l r : BinaryTree Nat) (positive fresh has path shape) :
    Date.Cold (c.cut right x date p l r positive fresh has path shape).clock ((date+1 : Nat) : Int)
      (c.cut right x date p l r positive fresh has path shape).tree := by
  rw [c.cut_tree,c.cut_clock]
  have ordinaryCold := Date.next_fresh x fresh
  have cold : Date.Cold (Date.paint c.clock (date : Int) c.tree x) ((date+1 : Nat) : Int)
      (p.finish c.tree x) := by
    intro y ym
    exact ordinaryCold y (Date.next_member.2 ((p.finish_member path).1 ym))
  rw [shape] at cold
  cases right
  · exact fun y ym => cold y (.left ym)
  · exact fun y ym => cold y (.right ym)

def lossHits (c : TrackedComponent) (x : Nat) : Finset Nat := lossVisits c.tree c.flag x

theorem row_marks (c : TrackedComponent) (x date : Nat) (p : Packing Nat) (l r : BinaryTree Nat)
    (positive : 0 < date) (fresh : Date.Cold c.clock (date : Int) c.tree)
    (has : x ∈ c.tree) (path : p.frames = (descend c.tree x).2)
    (shape : p.finish c.tree x = .node x l r) :
    (Date.marks c.clock c.tree x).card ≤ (firstHits c.tree c.clock x).card + 4 + (c.lossHits x).card := by
  have raw := (c.cut false x date p l r positive fresh has path shape).past.row_marks (Fin.last c.steps)
  simpa only [cut,DatedBranch.snoc,BranchTrace.snoc,Fin.lastCases_castSucc,Fin.lastCases_last,
    DatedBranch.firstAt,DatedBranch.losersAt,tree,clock,flag,lossHits] using raw

end TrackedComponent
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.TrackedComponent.cut
#print axioms SplaySplit.Perturbed.TrackedComponent.row_marks
