import SplaySplit.PerturbedPlanRequests
import SplaySplit.AtomCenter

namespace SplaySplit.Perturbed.CompletePlan
open BinaryTree SplayTree SplayOrdinary SplayLaminar.Preorder Finset
noncomputable section

/-- The static center lives in every actual retained row component that
meets its atom. This is the precise bridge to the real extracted branch. -/
theorem atom_center {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    (some : ∃ z ∈ R, z ∈ T) {c y : Nat} (ym : y ∈ T)
    (yc : color ((plan.skeleton bst).forkNames R) y = c) :
    ∃ center ∈ R, center ∈ T ∧ color ((plan.skeleton bst).forkNames R) center = c ∧
      ∀ entry ∈ plan.entries, entry.2.source ∈ R →
        ∀ w ∈ entry.2.tree, color ((plan.skeleton bst).forkNames R) w = c →
          center ∈ entry.2.tree := by
  let H := plan.skeleton bst
  have keys (w : Nat) : w ∈ H.input ↔ w ∈ T := by
    change w ∈ plan.queryTree ↔ w ∈ T
    rw [mem_iff_mem_toKeyList, mem_iff_mem_toKeyList, plan.query_keys]
  have someQ : ∃ z ∈ R, z ∈ H.input := by
    obtain ⟨z, zr, zt⟩ := some
    exact ⟨z, zr, (keys z).2 zt⟩
  obtain ⟨z, zr, zc, property⟩ := H.static_atom_center closed someQ ((keys y).2 ym) yc
  have valid := mem_range.1 (mem_filter.1 zr).1
  refine ⟨(H.row z).key, (mem_filter.1 zr).2,
    (keys _).1 (request_in (H.row_mem valid)), zc, ?_⟩
  intro entry member kept w inside wc
  have qm := plan.entry_request member
  obtain ⟨u, uv, key⟩ := H.query_date (request_in qm)
  have eq := H.request_unique (H.row_mem uv) qm key
  have same := (plan.entry_agrees member).2
  have retained : u ∈ H.rowsOf R := mem_filter.2 ⟨mem_range.2 uv, by
    rw [eq, ←same]
    exact kept⟩
  have wq : w ∈ (H.row u).tree := by
    rw [eq]
    exact (plan.entry_support member).1 inside
  exact (plan.entry_support member).2 (by
    rw [←eq]
    exact property u retained w wq wc)

end
end SplaySplit.Perturbed.CompletePlan
#print axioms SplayLaminar.Preorder.Execution.static_atom_center
#print axioms SplaySplit.Perturbed.CompletePlan.atom_center
