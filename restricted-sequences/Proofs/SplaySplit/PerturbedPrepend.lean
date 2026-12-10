import SplaySplit.PerturbedBranch
import SplaySplit.PerturbedContactLog

/-! Prepend a genuine parent split to a literal daughter branch. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def cons (T : Tree) (x : Nat) (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (present : x ∈ T)
    (split : ∃ l r, p.finish T x = .node x l r ∧ (H.tree 0 = l ∨ H.tree 0 = r)) :
    BranchTrace (n + 1) where
  tree := Fin.cons T H.tree
  query := Fin.cons x H.query
  packing := Fin.cons p H.packing
  path := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero,Fin.castSucc_zero] using path
    · simpa only [←Fin.succ_castSucc,Fin.cons_succ] using H.path j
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

@[simp] theorem cons_tree_zero (T x p path bst present split) :
    (H.cons T x p path bst present split).tree 0 = T := rfl

@[simp] theorem cons_tree_succ (T x p path bst present split) (i : Fin (n + 1)) :
    (H.cons T x p path bst present split).tree i.succ = H.tree i := rfl

@[simp] theorem cons_query_zero (T x p path bst present split) :
    (H.cons T x p path bst present split).query 0 = x := rfl

@[simp] theorem cons_query_succ (T x p path bst present split) (i : Fin n) :
    (H.cons T x p path bst present split).query i.succ = H.query i := rfl

@[simp] theorem cons_packing_zero (T x p path bst present split) :
    (H.cons T x p path bst present split).packing 0 = p := rfl

@[simp] theorem cons_packing_succ (T x p path bst present split) (i : Fin n) :
    (H.cons T x p path bst present split).packing i.succ = H.packing i := rfl

def physicalRows : List Row := List.ofFn (fun i => ⟨H.tree i.castSucc, H.query i,H.packing i⟩)

@[simp] theorem cons_physicalRows (T x p path bst present split) :
    (H.cons T x p path bst present split).physicalRows = ⟨T, x,p⟩ :: H.physicalRows := by
  simp only [physicalRows, List.ofFn_succ, Fin.castSucc_zero, cons_tree_zero,
    cons_query_zero,cons_packing_zero, ←Fin.succ_castSucc, cons_tree_succ, cons_query_succ,cons_packing_succ]

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.cons
