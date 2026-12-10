import SplaySplit.PerturbedExteriorColor
import SplayLaminar.PacketStarts

/-! Concrete retention and footprint statements for a two-sided exterior
phase of destructive Splay. A single surviving key in the interval forces
the genuine daughter to keep its entire clipped state. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem keepsBand_of_survivor {lo hi y : Nat} (i : Fin n)
    (out : H.query i < lo ∨ hi < H.query i)
    (alive : y ∈ H.tree i.succ) (lower : lo ≤ y) (upper : y ≤ hi) :
    H.KeepsBand i lo hi := by
  obtain ⟨l, r, result, next⟩ := H.split i
  have ordered := (H.packing i).finish_bst (H.path i) (H.bst i.castSucc)
  rw [result] at ordered
  unfold KeepsBand
  rw [result]
  rcases out with low | high
  · rcases next with left | right
    · have small := lt_of_IsBST_left _ _ _ ordered (left ▸ alive)
      omega
    · simp [right, clip, low]
  · have notLow : ¬H.query i < lo := by omega
    rcases next with left | right
    · simp [left, clip, notLow, high]
    · have large := gt_of_IsBST_right _ _ _ ordered (right ▸ alive)
      omega

def footprint (a b : Fin (n + 1)) (lo hi : Nat) : Finset Nat :=
  (during a b).biUnion (fun i => (H.rowHits i lo hi).toFinset)

theorem footprint_size (a b : Fin (n + 1)) (lo hi : Nat) :
    (H.footprint a b lo hi).card ≤
      ∑ i ∈ during a b, (H.rowHits i lo hi).length :=
  card_biUnion_le.trans (sum_le_sum (fun _ _ => List.toFinset_card_le _))

theorem footprint_palette (a b : Fin (n + 1)) (lo hi : Nat) (f : Nat → Nat) :
    (H.footprint a b lo hi).image f ⊆ palette (clip lo hi (H.tree a)) f := by
  intro c cm
  obtain ⟨y, ym, fy⟩ := mem_image.1 cm
  obtain ⟨i, im, hit⟩ := mem_biUnion.1 ym
  obtain ⟨seen, within⟩ := List.mem_filter.1 (List.mem_toFinset.1 hit)
  have early : y ∈ H.tree a := H.keys_antitone y
    (show a ≤ i.castSucc from (during_mem.1 im).1) (visited_mem seen)
  have clipped : y ∈ (clip lo hi (H.tree a)).inorder := by
    rw [clip_filter _ (H.bst a)]
    exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 early, within⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨y, clipped, fy⟩)

/-- Each fixed precision makes the raw physical-volume coefficient as
small as desired. Both exterior approach directions may alternate. -/
theorem exterior_absorb {lo hi : Nat} (bounds : lo ≤ hi)
    (a b : Fin (n + 1)) (period : a ≤ b)
    (out : ∀ i ∈ during a b, H.query i < lo ∨ hi < H.query i)
    (kept : ∀ i ∈ during a b, H.KeepsBand i lo hi)
    (f : Nat → Nat) (mono : Monotone f) (e : Nat) (positive : 1 ≤ e) :
    e * (∑ i ∈ during a b, (colors f (H.rowHits i lo hi)).card) ≤
      15 * e * (∑ i ∈ during a b, H.positive i lo hi) +
        2 * e * (∑ i ∈ during a b, H.singleFee i lo hi) +
        4 * e * (palette (clip lo hi (H.tree a)) f).card * (1 + Nat.clog 2 (4 * e)) +
          ∑ i ∈ during a b, (H.rowHits i lo hi).length := by
  let U := H.footprint a b lo hi
  have raw := H.color_span bounds a b period out kept f mono U
    (fun i im y hit => mem_biUnion.2 ⟨i, im, List.mem_toFinset.2 hit⟩)
    (4 * e) (by omega)
  have size := H.footprint_size a b lo hi
  have labels := card_le_card (H.footprint_palette a b lo hi f)
  change U.card ≤ _ at size
  change (U.image f).card ≤ _ at labels
  have first := Nat.mul_le_mul_left 4 size
  have second := Nat.mul_le_mul_right (1 + Nat.clog 2 (4 * e))
    (Nat.mul_le_mul_left (4 * (4 * e)) labels)
  nlinarith only [raw, first, second]

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.keepsBand_of_survivor
#print axioms SplaySplit.Perturbed.BranchTrace.footprint_palette
#print axioms SplaySplit.Perturbed.BranchTrace.exterior_absorb
