import SplaySplit.DatedBranch

/-! Construct dated lineages by actual splits. No history premises are
postulated: the old lineage is copied and the new clock/loser bit is the
literal native update. Both genuine daughters can use this constructor. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace DatedBranch
variable {n : Nat} (A : DatedBranch n)

def root (P : BinaryTree Nat) (bst : P.IsBST) : DatedBranch 0 where
  toBranchTrace := {
    tree := fun _ => P
    query := Fin.elim0
    initial_bst := bst
    present := fun i => Fin.elim0 i
    split := fun i => Fin.elim0 i }
  when := Fin.elim0
  positive := fun i => Fin.elim0 i
  clock := fun _ => Date.initial P
  flag := fun _ _ => false
  initial_clock := rfl
  initial_flag := rfl
  clock_step := fun i => Fin.elim0 i
  flag_step := fun i => Fin.elim0 i
  valid := fun _ => Date.initial_valid bst

def nextFlag (x : Nat) (y : Nat) : Bool :=
  paintFlag (A.flag (Fin.last n)) (A.tree (Fin.last n)) x y

def snoc (x date : Nat) (next : BinaryTree Nat) (datePos : 0 < date)
    (fresh : Date.Cold (A.clock (Fin.last n)) (date : Int) (A.tree (Fin.last n)))
    (has : x ∈ A.tree (Fin.last n))
    (split : ∃ l r, splay (A.tree (Fin.last n)) x = .node x l r ∧ (next = l ∨ next = r)) :
    DatedBranch (n + 1) where
  toBranchTrace := A.toBranchTrace.snoc x next has split
  when := Fin.lastCases date A.when
  positive := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using datePos
    · simpa only [Fin.lastCases_castSucc] using A.positive j
  clock := Fin.lastCases (Date.paint (A.clock (Fin.last n)) (date : Int) (A.tree (Fin.last n)) x) A.clock
  flag := Fin.lastCases (A.nextFlag x) A.flag
  initial_clock := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
    simpa only [Fin.lastCases_castSucc, BranchTrace.snoc_tree_old] using A.initial_clock
  initial_flag := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
    simpa only [Fin.lastCases_castSucc] using A.initial_flag
  clock_step := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old, BranchTrace.snoc_query_last]
    · simpa only [←Fin.castSucc_succ, Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old, BranchTrace.snoc_query_old] using A.clock_step j
  flag_step := by
    intro i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, nextFlag,
        BranchTrace.snoc_tree_old, BranchTrace.snoc_query_last]
    · simpa only [←Fin.castSucc_succ, Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old, BranchTrace.snoc_query_old] using A.flag_step j y
  valid := by
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · simp only [Fin.lastCases_last, BranchTrace.snoc_tree_last]
      have post := Date.row_valid (A.bst (Fin.last n)) has fresh (A.valid (Fin.last n))
      obtain ⟨l, r, shape, chosen⟩ := split
      rw [shape] at post
      rcases chosen with left | right
      · rw [left]
        exact post.2.2.1
      · rw [right]
        exact post.2.2.2
    · simpa only [Fin.lastCases_castSucc, BranchTrace.snoc_tree_old] using A.valid j

@[simp] theorem snoc_clock_old (x date : Nat) (next : BinaryTree Nat) (positive fresh has split)
    (s : Fin (n + 1)) : (A.snoc x date next positive fresh has split).clock s.castSucc = A.clock s := by
  simp only [snoc, Fin.lastCases_castSucc]

@[simp] theorem snoc_clock_last (x date : Nat) (next : BinaryTree Nat) (positive fresh has split) :
    (A.snoc x date next positive fresh has split).clock (Fin.last (n + 1)) =
      Date.paint (A.clock (Fin.last n)) (date : Int) (A.tree (Fin.last n)) x := by
  simp only [snoc, Fin.lastCases_last]

@[simp] theorem snoc_flag_last (x date : Nat) (next : BinaryTree Nat) (positive fresh has split) :
    (A.snoc x date next positive fresh has split).flag (Fin.last (n + 1)) = A.nextFlag x := by
  simp only [snoc, Fin.lastCases_last]

end DatedBranch
end
end SplaySplit
#print axioms SplaySplit.DatedBranch.root
#print axioms SplaySplit.DatedBranch.snoc
