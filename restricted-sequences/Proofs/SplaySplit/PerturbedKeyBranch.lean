import SplaySplit.PerturbedPlanBranch
import SplaySplit.PerturbedAppend

/-! The complete physical branch relevant to one key, including its own
last request. This form is used to transport consecutive loss contacts
and two-tip winning brackets from branches to the full split log. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem snoc_physicalRows (x : Nat) (p : Packing Nat) (next : Tree) (has path split) :
    (H.snoc x p next has path split).physicalRows =
      H.physicalRows ++ [⟨H.tree (Fin.last n), x,p⟩] := by
  rw [physicalRows, List.ofFn_succ']
  simp only [snoc_tree_old, snoc_query_old, snoc_query_last,snoc_packing_old,snoc_packing_last, List.concat_eq_append, physicalRows]

end BranchTrace
namespace CompletePlan

theorem key_branch {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) {y : Nat} (has : y ∈ T) :
    ∃ n, ∃ H : BranchTrace (n + 1), H.tree 0 = T ∧ H.query (Fin.last n) = y ∧
      H.physicalRows = plan.rows.filter (fun row => decide (y ∈ row.tree)) := by
  obtain ⟨n, B, start, rows, finish, alive⟩ := plan.branch bst has
  let p := plan.terminalPacking y
  have lastMember : (⟨plan.terminal y,y,p⟩ : Row) ∈ plan.rows := by
    have member : (⟨plan.terminal y,y,p⟩ : Row) ∈
        plan.rows.filter (fun row => decide (y ∈ row.tree)) := by
      rw [plan.live_rows bst has]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    exact (List.mem_filter.mp member).1
  have path : p.frames = (descend (B.tree (Fin.last n)) y).2 := by
    rw [finish]
    exact plan.path_valid _ lastMember
  obtain ⟨l,r,_,result⟩ := p.finish_groups (B.bst (Fin.last n)) alive
  let left := (p.groups .R).foldl (place .R) l
  let right := (p.groups .L).foldl (place .L) r
  let H := B.snoc y p left alive path ⟨left,right,result,.inl rfl⟩
  refine ⟨n, H, ?_, ?_, ?_⟩
  · change H.tree (0 : Fin (n + 1)).castSucc = T
    simpa only [H, BranchTrace.snoc_tree_old] using start
  · exact B.snoc_query_last ..
  · rw [plan.live_rows bst has]
    simp only [H, p, BranchTrace.snoc_physicalRows, rows, finish]

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.key_branch
