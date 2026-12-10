import SplaySplit.BranchTrace

/-! Append one genuine split to an existing ancestral branch. This is
the lineage operation used when an active forest component is split. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def snoc (x : Nat) (next : BinaryTree Nat) (present : x ∈ H.tree (Fin.last n))
    (split : ∃ l r, splay (H.tree (Fin.last n)) x = .node x l r ∧ (next = l ∨ next = r)) :
    BranchTrace (n + 1) where
  tree := Fin.lastCases next H.tree
  query := Fin.lastCases x H.query
  initial_bst := by
    change ((Fin.lastCases (motive := fun _ : Fin (n + 2) => BinaryTree Nat) next H.tree)
      (0 : Fin (n + 1)).castSucc).IsBST
    simpa only [Fin.lastCases_castSucc] using H.initial_bst
  present := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using present
    · simpa only [Fin.lastCases_castSucc] using H.present j
  split := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc] using split
    · simpa only [←Fin.castSucc_succ, Fin.lastCases_castSucc] using H.split j

@[simp] theorem snoc_tree_old (x : Nat) (next : BinaryTree Nat) (has split)
    (s : Fin (n + 1)) : (H.snoc x next has split).tree s.castSucc = H.tree s := by
  simp only [snoc, Fin.lastCases_castSucc]

@[simp] theorem snoc_tree_last (x : Nat) (next : BinaryTree Nat) (has split) :
    (H.snoc x next has split).tree (Fin.last (n + 1)) = next := by
  simp only [snoc, Fin.lastCases_last]

@[simp] theorem snoc_query_old (x : Nat) (next : BinaryTree Nat) (has split)
    (i : Fin n) : (H.snoc x next has split).query i.castSucc = H.query i := by
  simp only [snoc, Fin.lastCases_castSucc]

@[simp] theorem snoc_query_last (x : Nat) (next : BinaryTree Nat) (has split) :
    (H.snoc x next has split).query (Fin.last n) = x := by
  simp only [snoc, Fin.lastCases_last]

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.BranchTrace.snoc
