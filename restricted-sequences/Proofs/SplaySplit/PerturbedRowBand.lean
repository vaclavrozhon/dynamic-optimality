import SplaySplit.PerturbedPlanRequests
import SplaySplit.PerturbedCenteredBand

/-! Interval costs on the actual row log, compatible definitionally with
the centered branch theorem. Palettes are taken in the true initial tree. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe SplayLaminar.Packet Finset
open DequeSplay DequeSplay.StaticPath
noncomputable section

namespace Row
def bandHits (lo hi : Nat) (row : Row) := hitsIn lo hi row.tree row.source
def bandPrice (f : Nat → Nat) (lo hi : Nat) (row : Row) := (colors f (row.bandHits lo hi)).card
def bandVolume (lo hi : Nat) (row : Row) := (row.bandHits lo hi).length
/-- Own the exception by its actual band key, for summation across atoms. -/
def bandExtra (lo hi : Nat) (row : Row) :=
  ((row.bandHits lo hi).toFinset ∩ row.packing.extraKeys.toFinset).card

theorem bandExtra_positive {lo hi : Nat} {row : Row}
    (positive : 0 < row.bandExtra lo hi) : ∃ y, y ∈ row.bandHits lo hi := by
  obtain ⟨y,ym⟩ := Finset.card_pos.mp positive
  exact ⟨y,List.mem_toFinset.mp (Finset.mem_inter.mp ym).1⟩

theorem band_member {lo hi : Nat} {row : Row} {y : Nat} (member : y ∈ row.bandHits lo hi) :
    y ∈ row.tree ∧ lo ≤ y ∧ y ≤ hi := by
  obtain ⟨hit, bounds⟩ := List.mem_filter.1 member
  exact ⟨visited_mem hit, of_decide_eq_true bounds⟩

theorem bandPrice_positive {lo hi : Nat} {row : Row} {f : Nat → Nat}
    (positive : 0 < row.bandPrice f lo hi) : ∃ y, y ∈ row.bandHits lo hi := by
  obtain ⟨c, cm⟩ := card_pos.1 positive
  obtain ⟨y, ym, _⟩ := mem_image.1 cm
  exact ⟨y, List.mem_toFinset.1 ym⟩

theorem bandVolume_positive {lo hi : Nat} {row : Row}
    (positive : 0 < row.bandVolume lo hi) : ∃ y, y ∈ row.bandHits lo hi := by
  have non : row.bandHits lo hi ≠ [] := by
    intro empty
    simp only [bandVolume, empty, List.length_nil] at positive
    omega
  exact List.exists_mem_of_ne_nil _ non

theorem band_palette {T : Tree} (bst : T.IsBST) (row : Row)
    (support : ∀ y ∈ row.tree, y ∈ T) (lo hi : Nat) (f : Nat → Nat) :
    row.bandPrice f lo hi ≤ (palette (clip lo hi T) f).card := by
  have sub : (row.bandHits lo hi).toFinset ⊆ (clip lo hi T).inorder.toFinset := by
    intro y ym
    have hit := List.mem_toFinset.1 ym
    have onInput := support y (band_member hit).1
    have bounds := (List.mem_filter.1 hit).2
    apply List.mem_toFinset.2
    rw [clip_filter T bst lo hi]
    exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 onInput, bounds⟩
  have palettes : palette (clip lo hi T) f = (clip lo hi T).inorder.toFinset.image f := by
    ext c
    simp only [palette, List.mem_toFinset, List.mem_map, mem_image]
  simpa only [bandPrice, colors, palettes] using
    (card_le_card (image_subset_image (f := f) sub))
end Row

namespace BranchTrace
theorem physicalRows_sum {n : Nat} (H : BranchTrace n) (weight : Row → Nat) :
    (H.physicalRows.map weight).sum = ∑ i : Fin n, weight ⟨H.tree i.castSucc, H.query i,H.packing i⟩ := by
  simp only [physicalRows, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
end BranchTrace

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.Row.band_palette
#print axioms SplaySplit.Perturbed.BranchTrace.physicalRows_sum
