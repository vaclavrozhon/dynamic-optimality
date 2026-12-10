import SplaySplit.PerturbedAtomTariff
import SplayLaminar.RetainedColorPool

/-! Exact finite atom counts on the physical row log. The atom partition
and the fine palette use static ordered-key colors, while path volumes
remain the native physical ones. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe SplayLaminar.Packet Finset
open SplayLaminar.Preorder DequeSplay DequeSplay.StaticPath
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Row
def atomKeys (D : Finset Nat) (c : Nat) (row : Row) :=
  row.hits.filter (fun y => color D y = c)
def atomPrice (R D : Finset Nat) (c : Nat) (row : Row) :=
  ((row.atomKeys D c).image (color R)).card
def atomVolume (D : Finset Nat) (c : Nat) (row : Row) := (row.atomKeys D c).card

theorem atomKeys_subset {T : Tree} (row : Row) (support : ∀ y ∈ row.tree, y ∈ T)
    (D : Finset Nat) (c : Nat) :
    row.atomKeys D c ⊆ T.toKeyList.toFinset.filter (fun y => color D y = c) := by
  intro y ym
  obtain ⟨hit, col⟩ := mem_filter.1 ym
  exact mem_filter.2 ⟨List.mem_toFinset.2
    (mem_iff_mem_toKeyList.1 (support y (visited_mem (List.mem_toFinset.1 hit)))), col⟩

theorem band_atom_keys {T : Tree} (row : Row) (support : ∀ y ∈ row.tree, y ∈ T)
    {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    (row.bandHits lo hi).toFinset = row.atomKeys D c := by
  ext y
  simp only [bandHits, hitsIn, atomKeys, hits, List.mem_toFinset, List.mem_filter,
    mem_filter, inRange, decide_eq_true_eq]
  exact and_congr_right (fun hit => span y (support y (visited_mem hit)))

theorem band_atom_price {T : Tree} (row : Row) (support : ∀ y ∈ row.tree, y ∈ T)
    (R : Finset Nat) {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    row.bandPrice (color R) lo hi = row.atomPrice R D c := by
  simp only [bandPrice, colors, atomPrice, row.band_atom_keys support span]

theorem band_atom_volume {T : Tree} (row : Row) (bst : row.tree.IsBST)
    (support : ∀ y ∈ row.tree, y ∈ T) {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    row.bandVolume lo hi = row.atomVolume D c := by
  have unique : (row.bandHits lo hi).Nodup := (visited_nodup _ bst).filter _
  rw [bandVolume, ←List.toFinset_card_of_nodup unique, row.band_atom_keys support span]
  rfl

theorem atom_prices (R D : Finset Nat) (sub : D ⊆ R) (row : Row) :
    (∑ c ∈ Execution.atoms D, row.atomPrice R D c) = (row.hits.image (color R)).card :=
  Execution.refined_palette sub row.hits

theorem atom_volumes (D : Finset Nat) (row : Row) :
    (∑ c ∈ Execution.atoms D, row.atomVolume D c) = row.hits.card := by
  simp only [atomVolume, atomKeys]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_eq_self.2 (fun y _ => mem_range.2 (color_live D y))

/-- A physical atom owns only its actual extra-single keys. -/
def atomExtra (D : Finset Nat) (c : Nat) (row : Row) :=
  (row.atomKeys D c ∩ row.packing.extraKeys.toFinset).card

theorem band_atom_extra {T : Tree} (row : Row) (support : ∀ y ∈ row.tree, y ∈ T)
    {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    row.bandExtra lo hi = row.atomExtra D c := by
  unfold bandExtra atomExtra
  rw [row.band_atom_keys support span]

theorem atom_extras (D : Finset Nat) (row : Row) :
    (∑ c ∈ Execution.atoms D, row.atomExtra D c) ≤ row.packing.extra := by
  let E := row.hits ∩ row.packing.extraKeys.toFinset
  have fiber (c : Nat) : row.atomKeys D c ∩ row.packing.extraKeys.toFinset =
      E.filter (fun y => color D y = c) := by
    ext y
    simp only [atomKeys,E,mem_inter,mem_filter]
    tauto
  have sum : (∑ c ∈ Execution.atoms D, row.atomExtra D c) = E.card := by
    simp only [atomExtra,fiber]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_eq_self.2 (fun y _ => mem_range.2 (color_live D y))
  rw [sum]
  exact (card_le_card inter_subset_right).trans (List.toFinset_card_le _)

end Row

theorem clip_atom_keys {T : Tree} (bst : T.IsBST) {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    (clip lo hi T).inorder.toFinset = T.toKeyList.toFinset.filter (fun y => color D y = c) := by
  ext y
  rw [clip_filter T bst lo hi]
  simp only [List.mem_toFinset, List.mem_filter, mem_filter, inRange, decide_eq_true_eq]
  exact and_congr_right (fun key => span y (mem_iff_mem_toKeyList.2 key))

theorem palette_atom_keys {T : Tree} (bst : T.IsBST) (R : Finset Nat)
    {D : Finset Nat} {lo hi c : Nat}
    (span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c) :
    (palette (clip lo hi T) (color R)).card =
      ((T.toKeyList.toFinset.filter (fun y => color D y = c)).image (color R)).card := by
  have eq : palette (clip lo hi T) (color R) =
      (clip lo hi T).inorder.toFinset.image (color R) := by
    ext col
    simp only [palette, List.mem_toFinset, List.mem_map, mem_image]
  rw [eq, clip_atom_keys bst span]

theorem sum_list_atoms (rows : List Row) (D : Finset Nat) (weight : Nat → Row → Nat) :
    (∑ c ∈ Execution.atoms D, (rows.map (weight c)).sum) =
      (rows.map (fun row => ∑ c ∈ Execution.atoms D, weight c row)).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

namespace CompletePlan
def retainedRows {T : Tree} (plan : CompletePlan T) (R : Finset Nat) :=
  plan.rows.filter (fun row => decide (row.source ∈ R))
def retainedFine {T : Tree} (plan : CompletePlan T) (R : Finset Nat) :=
  ((plan.retainedRows R).map (fun row => (row.hits.image (color R)).card)).sum
def retainedVolume {T : Tree} (plan : CompletePlan T) (R : Finset Nat) :=
  ((plan.retainedRows R).map (fun row => row.hits.card)).sum
def retainedAtom {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) (c : Nat) :=
  ((plan.retainedRows R).map (Row.atomPrice R D c)).sum
def retainedAtomVolume {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) (c : Nat) :=
  ((plan.retainedRows R).map (Row.atomVolume D c)).sum

theorem retained_atoms {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) (sub : D ⊆ R) :
    (∑ c ∈ Execution.atoms D, plan.retainedAtom R D c) = plan.retainedFine R := by
  simp only [retainedAtom, sum_list_atoms, Row.atom_prices R D sub, retainedFine]

theorem retained_atom_volumes {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) :
    (∑ c ∈ Execution.atoms D, plan.retainedAtomVolume R D c) = plan.retainedVolume R := by
  simp only [retainedAtomVolume, sum_list_atoms, Row.atom_volumes, retainedVolume]

/-- One actual extra budget for all retained rows, before atom subdivision. -/
def retainedExtra {T : Tree} (plan : CompletePlan T) (R : Finset Nat) :=
  ((plan.retainedRows R).map (fun row => row.packing.extra)).sum

def retainedAtomExtra {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) (c : Nat) :=
  ((plan.retainedRows R).map (Row.atomExtra D c)).sum

/-- Atom subdivision never charges the same physical extra key twice. -/
theorem retained_atom_extras {T : Tree} (plan : CompletePlan T) (R D : Finset Nat) :
    (∑ c ∈ Execution.atoms D, plan.retainedAtomExtra R D c) ≤ plan.retainedExtra R := by
  have compare (rows : List Row) :
      (rows.map (fun row => ∑ c ∈ Execution.atoms D, row.atomExtra D c)).sum ≤
        (rows.map (fun row => row.packing.extra)).sum := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      exact Nat.add_le_add (row.atom_extras D) ih
  simpa only [retainedAtomExtra,sum_list_atoms,retainedExtra] using compare (plan.retainedRows R)

end CompletePlan

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.retained_atoms
#print axioms SplaySplit.Perturbed.CompletePlan.retained_atom_volumes
#print axioms SplaySplit.Perturbed.palette_atom_keys

#print axioms SplaySplit.Perturbed.Row.atom_extras
#print axioms SplaySplit.Perturbed.CompletePlan.retained_atom_extras
