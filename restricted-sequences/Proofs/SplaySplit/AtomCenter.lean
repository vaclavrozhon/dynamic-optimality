import SplaySplit.PlanRequests

/-! The last retained owner of a fork-gap atom is below every retained
source whose query subtree meets that atom. This uses only the static
query tree and the retained set, independently of any access algorithm. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H : Execution)

theorem retained_above_owner {R : Finset Nat} {u v y : Nat}
    (um : u ∈ H.rowsOf R) (vm : v ∈ H.rowsOf R)
    (owner : Owns R (H.row v) y) (inside : y ∈ (H.row u).tree) : u ≤ v := by
  by_contra no
  have vu : v < u := Nat.lt_of_not_ge no
  have valid := mem_range.1 (mem_filter.1 um).1
  rcases owner.2 with source | drop
  · exact (H.after vu valid).1 (source ▸ inside)
  · have onInput := (request_branch (H.row_mem (mem_range.1 (mem_filter.1 vm).1))).key_mem
      (owned_inside owner)
    have all : y ∈ H.allNames := List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 onInput)
    exact H.discard_before vu um (mem_filter.2 ⟨all, drop⟩) inside

/-- Every occupied atom of an upper retained set has a retained center.
Every retained query subtree meeting that atom contains the center. -/
theorem static_atom_center {R : Finset Nat} (closed : H.Closed R)
    (some : ∃ z ∈ R, z ∈ H.input) {c y : Nat} (ym : y ∈ H.input)
    (yc : color (H.forkNames R) y = c) :
    ∃ z ∈ H.rowsOf R, color (H.forkNames R) (H.row z).key = c ∧
      ∀ u ∈ H.rowsOf R, ∀ w ∈ (H.row u).tree,
        color (H.forkNames R) w = c → (H.row z).key ∈ (H.row u).tree := by
  have ownerDate (w : Nat) (wm : w ∈ H.input) :
      ∃ v ∈ H.rowsOf R, Owns R (H.row v) w := by
    obtain ⟨q, qm, owns⟩ := owner_exists H.input R closed some wm
    obtain ⟨v, valid, key⟩ := H.query_date (request_in qm)
    have eq := H.request_unique (H.row_mem valid) qm key
    have actual : Owns R (H.row v) w := by simpa only [eq] using owns
    exact ⟨v, mem_filter.2 ⟨mem_range.2 valid, actual.1⟩, actual⟩
  let O := (H.rowsOf R).filter (fun v => color (H.forkNames R) (H.row v).key = c)
  have non : O.Nonempty := by
    obtain ⟨v, vm, owner⟩ := ownerDate y ym
    have vc := H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 vm).1)) owner
    exact ⟨v, mem_filter.2 ⟨vm, vc.symm.trans yc⟩⟩
  let z := O.max' non
  have zm : z ∈ O := O.max'_mem non
  obtain ⟨zr, zc⟩ := mem_filter.1 zm
  refine ⟨z, zr, zc, ?_⟩
  intro u ur w inside wc
  have uValid := mem_range.1 (mem_filter.1 ur).1
  obtain ⟨v, vr, owner⟩ := ownerDate w ((request_branch (H.row_mem uValid)).key_mem inside)
  have vValid := mem_range.1 (mem_filter.1 vr).1
  have vc : color (H.forkNames R) (H.row v).key = c :=
    (H.owned_color (H.row_mem vValid) owner).symm.trans wc
  have vz : v ≤ z := O.le_max' v (mem_filter.2 ⟨vr, vc⟩)
  have below : (H.row z).key ∈ (H.row v).tree := by
    rcases vz.eq_or_lt with same | strict
    · rw [same]
      exact request_key _
    · exact (H.atom_chain closed vr zr strict (vc.trans zc.symm)).key_mem (request_key _)
  have uv := H.retained_above_owner ur vr owner inside
  rcases uv.eq_or_lt with same | strict
  · simpa only [same] using below
  · exact ((H.after strict vValid).2 w inside (owned_inside owner)).key_mem below

end
end SplayLaminar.Preorder.Execution

namespace SplaySplit.CompletePlan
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
end SplaySplit.CompletePlan
#print axioms SplayLaminar.Preorder.Execution.static_atom_center
#print axioms SplaySplit.CompletePlan.atom_center
