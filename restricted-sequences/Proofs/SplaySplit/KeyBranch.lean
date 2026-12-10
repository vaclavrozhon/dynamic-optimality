import SplaySplit.PlanBranch
import SplaySplit.Append

/-! The complete physical branch relevant to one key, including its own
last request. This form is used to transport consecutive loss contacts
and two-tip winning brackets from branches to the full split log. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem snoc_physicalRows (x : Nat) (next : Tree) (has split) :
    (H.snoc x next has split).physicalRows =
      H.physicalRows ++ [⟨H.tree (Fin.last n), x⟩] := by
  rw [physicalRows, List.ofFn_succ']
  simp only [snoc_tree_old, snoc_query_old, snoc_query_last, List.concat_eq_append, physicalRows]

end BranchTrace
namespace CompletePlan

theorem key_branch {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) {y : Nat} (has : y ∈ T) :
    ∃ n, ∃ H : BranchTrace (n + 1), H.tree 0 = T ∧ H.query (Fin.last n) = y ∧
      H.physicalRows = plan.rows.filter (fun row => decide (y ∈ row.tree)) := by
  obtain ⟨n, B, start, rows, finish, alive⟩ := plan.branch bst has
  obtain ⟨l, r, result⟩ := splay_root_of_contains' (B.tree (Fin.last n)) y
    (B.bst (Fin.last n)) alive
  let H := B.snoc y l alive ⟨l, r, result, .inl rfl⟩
  refine ⟨n, H, ?_, ?_, ?_⟩
  · change H.tree (0 : Fin (n + 1)).castSucc = T
    simpa only [H, BranchTrace.snoc_tree_old] using start
  · exact B.snoc_query_last ..
  · rw [plan.live_rows bst has]
    simp only [H, BranchTrace.snoc_physicalRows, rows, finish]

end CompletePlan
end
end SplaySplit
#print axioms SplaySplit.CompletePlan.key_branch
