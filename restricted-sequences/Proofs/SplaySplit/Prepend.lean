import SplaySplit.BranchTrace
import SplaySplit.ContactLog

/-! Prepend a genuine parent split to a literal daughter branch. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def cons (T : Tree) (x : Nat) (bst : T.IsBST) (present : x ∈ T)
    (split : ∃ l r, splay T x = .node x l r ∧ (H.tree 0 = l ∨ H.tree 0 = r)) :
    BranchTrace (n + 1) where
  tree := Fin.cons T H.tree
  query := Fin.cons x H.query
  initial_bst := bst
  present := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, Fin.castSucc_zero] using present
    · simpa only [←Fin.succ_castSucc, Fin.cons_succ] using H.present j
  split := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ] using split
    · simpa only [←Fin.succ_castSucc, Fin.cons_succ] using H.split j

@[simp] theorem cons_tree_zero (T x bst present split) :
    (H.cons T x bst present split).tree 0 = T := rfl

@[simp] theorem cons_tree_succ (T x bst present split) (i : Fin (n + 1)) :
    (H.cons T x bst present split).tree i.succ = H.tree i := rfl

@[simp] theorem cons_query_zero (T x bst present split) :
    (H.cons T x bst present split).query 0 = x := rfl

@[simp] theorem cons_query_succ (T x bst present split) (i : Fin n) :
    (H.cons T x bst present split).query i.succ = H.query i := rfl

def physicalRows : List Row := List.ofFn (fun i => ⟨H.tree i.castSucc, H.query i⟩)

@[simp] theorem cons_physicalRows (T x bst present split) :
    (H.cons T x bst present split).physicalRows = ⟨T, x⟩ :: H.physicalRows := by
  simp only [physicalRows, List.ofFn_succ, Fin.castSucc_zero, cons_tree_zero,
    cons_query_zero, ←Fin.succ_castSucc, cons_tree_succ, cons_query_succ]

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.BranchTrace.cons
