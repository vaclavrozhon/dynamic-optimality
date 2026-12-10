import SplaySplit.PerturbedRetainedTariff

/-! The actual retained-piece interval premise is discharged by the
static atom-center theorem. No contact or branch-history premise remains
in this single occupied-atom estimate. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe SplayLaminar.Packet Finset
open SplayLaminar.Preorder DequeSplay DequeSplay.StaticPath
noncomputable section
attribute [local instance] Classical.propDecidable
namespace CompletePlan

theorem retained_atom_tariff {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    (some : ∃ z ∈ R, z ∈ T) {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color ((plan.skeleton bst).forkNames R) y = c)
    (occupied : ∃ y ∈ T, lo ≤ y ∧ y ≤ hi) (e : Nat) (positive : 1 ≤ e) :
    e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
      (Row.bandPrice (color R) lo hi)).sum) ≤
      BranchTrace.centerScale e * ((palette (clip lo hi T) (color R)).card + R.card + 1) +
        BranchTrace.centerScale e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
          (Row.bandExtra lo hi)).sum) +
        (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
          (Row.bandVolume lo hi)).sum) + e * (palette (clip lo hi T) (color R)).card := by
  obtain ⟨y, ym, bounds⟩ := occupied
  obtain ⟨center, kept, has, centerColor, controls⟩ :=
    plan.atom_center bst closed some ym ((span y ym).1 bounds)
  obtain ⟨lower, upper⟩ := (span center has).2 centerColor
  have support : ∀ row ∈ plan.rows, row.source ∈ R →
      ∀ w ∈ row.bandHits lo hi, center ∈ row.tree := by
    intro row member retained w hit
    rw [←plan.entries_rows] at member
    obtain ⟨entry, em, eq⟩ := List.mem_map.1 member
    subst row
    have onInput := plan.row_key (by
      rw [←plan.entries_rows]
      exact List.mem_map.2 ⟨entry, em, rfl⟩) (Row.band_member hit).1
    have wc := (span w onInput).1 (Row.band_member hit).2
    exact controls entry em retained w (Row.band_member hit).1 wc
  exact plan.retained_interval_tariff bst closed lower upper has kept support e positive

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.retained_atom_tariff
