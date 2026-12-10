import SplaySplit.PerturbedCenteredUpper

/-! A complete colored tariff for a fixed rank interval on a genuine
destructive split branch with a final surviving center. Both approach
directions may alternate. No permutation-pattern hypothesis is used. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem enlarge {t C g G q Q V W : Nat}
    (labels : g ≤ G) (rows : q ≤ Q) (volume : V ≤ W) :
    C * (t^4 * (g + 1) + t^2 * (q + 1) + V) ≤
      C * (t^4 * (G + 1) + t^2 * (Q + 1) + W) := by
  apply Nat.mul_le_mul_left C
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right labels 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right rows 1))) volume

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem hits_subset {lo hi lower upper : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi)
    (i : Fin n) {y : Nat} (member : y ∈ H.rowHits i lower upper) : y ∈ H.rowHits i lo hi := by
  obtain ⟨seen, within⟩ := List.mem_filter.1 member
  have bounds := of_decide_eq_true within
  exact List.mem_filter.2 ⟨seen, decide_eq_true ⟨floor.trans bounds.1, bounds.2.trans cap⟩⟩

theorem row_volume_le {lo hi lower upper : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi)
    (i : Fin n) : (H.rowHits i lower upper).length ≤ (H.rowHits i lo hi).length := by
  have small : (H.rowHits i lower upper).Nodup :=
    (visited_nodup _ (H.bst i.castSucc)).filter _
  have large : (H.rowHits i lo hi).Nodup :=
    (visited_nodup _ (H.bst i.castSucc)).filter _
  rw [←List.toFinset_card_of_nodup small, ←List.toFinset_card_of_nodup large]
  exact card_le_card (fun y ym => List.mem_toFinset.2 (H.hits_subset floor cap i (List.mem_toFinset.1 ym)))

theorem row_positive_le {lo hi lower upper : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi)
    (i : Fin n) : H.positive i lower upper ≤ H.positive i lo hi := by
  unfold positive
  by_cases empty : H.rowHits i lower upper = []
  · simp [empty]
  · have non : H.rowHits i lo hi ≠ [] := by
      intro nil
      obtain ⟨y, ym⟩ := List.exists_mem_of_ne_nil _ empty
      have member := H.hits_subset floor cap i ym
      simpa [nil] using member
    simp [empty, non]

/-- Enlarging an interval enlarges its actual extra-key pool. -/
theorem row_fee_le {lo hi lower upper : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi)
    (i : Fin n) : H.singleFee i lower upper ≤ H.singleFee i lo hi := by
  apply card_le_card
  intro y ym
  obtain ⟨seen,paid⟩ := mem_inter.mp ym
  exact mem_inter.mpr ⟨List.mem_toFinset.mpr
    (H.hits_subset floor cap i (List.mem_toFinset.mp seen)),paid⟩

theorem center_row_colors {lo hi center : Nat} (lower : lo ≤ center) (upper : center ≤ hi)
    (i : Fin n) (f : Nat → Nat) :
    (colors f (H.rowHits i lo hi)).card ≤
      (colors f (H.rowHits i lo center)).card + (colors f (H.rowHits i center hi)).card := by
  apply (card_le_card (t := colors f (H.rowHits i lo center) ∪ colors f (H.rowHits i center hi)) ?_).trans
    (card_union_le _ _)
  intro c cm
  obtain ⟨y, ym, fy⟩ := mem_image.1 cm
  obtain ⟨seen, within⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
  have bounds := of_decide_eq_true within
  rcases le_total y center with left | right
  · exact mem_union_left _ (mem_image.2 ⟨y, List.mem_toFinset.2
      (List.mem_filter.2 ⟨seen, decide_eq_true ⟨bounds.1, left⟩⟩), fy⟩)
  · exact mem_union_right _ (mem_image.2 ⟨y, List.mem_toFinset.2
      (List.mem_filter.2 ⟨seen, decide_eq_true ⟨right, bounds.2⟩⟩), fy⟩)

theorem center_cubic {lo hi center : Nat} (lower : lo ≤ center) (upper : center ≤ hi)
    (last : center ∈ H.tree (Fin.last n)) (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i, lo ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip lo hi (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i, (colors f (H.rowHits i lo hi)).card) ≤
      4 * centerConstant * (t^4 * ((palette (clip lo hi (H.tree 0)) f).card + 1) +
        t^2 * ((∑ i, H.positive i lo hi) + (∑ i, H.singleFee i lo hi) + 1) + ∑ i, (H.rowHits i lo hi).length) := by
  let N := (H.tree 0).toKeyList.sum + hi
  have hn : hi ≤ N := Nat.le_add_left _ _
  have bound : ∀ y ∈ H.tree 0, y ≤ N := by
    intro y ym
    exact (List.single_le_sum (fun x _ => Nat.zero_le x) y (mem_iff_mem_toKeyList.1 ym)).trans
      (Nat.le_add_right _ _)
  let G := (palette (clip lo hi (H.tree 0)) f).card
  let Q := (∑ i, H.positive i lo hi) + (∑ i, H.singleFee i lo hi)
  let V := ∑ i, (H.rowHits i lo hi).length
  let budget := t^4 * (G + 1) + t^2 * (Q + 1) + V
  have lowEligible : ∀ i, lo ≤ H.query i → H.query i ≤ center →
      ∀ y ∈ (clip lo center (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i := by
    intro i lx xz y ym same
    exact single i lx (xz.trans upper) y (H.clip_key_back le_rfl (le_refl lo) upper ym) same
  have highEligible : ∀ i, center ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip center hi (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i := by
    intro i zx xh y ym same
    exact single i (lower.trans zx) xh y (H.clip_key_back le_rfl lower (le_refl hi) ym) same
  have low := H.lower_center_cubic lower last f mono lowEligible t positive
  have high := H.upper_center_cubic upper bound hn last f mono highEligible t positive
  have lowPalette := card_le_card (H.palette_restrict (a := 0) le_rfl (le_refl lo) upper f)
  have highPalette := card_le_card (H.palette_restrict (a := 0) le_rfl lower (le_refl hi) f)
  have lowRows : (∑ i, H.positive i lo center) + (∑ i, H.singleFee i lo center) ≤ Q :=
    Nat.add_le_add (sum_le_sum (fun i _ => H.row_positive_le (le_refl lo) upper i))
      (sum_le_sum (fun i _ => H.row_fee_le (le_refl lo) upper i))
  have highRows : (∑ i, H.positive i center hi) + (∑ i, H.singleFee i center hi) ≤ Q :=
    Nat.add_le_add (sum_le_sum (fun i _ => H.row_positive_le lower (le_refl hi) i))
      (sum_le_sum (fun i _ => H.row_fee_le lower (le_refl hi) i))
  have lowVolume : (∑ i, (H.rowHits i lo center).length) ≤ V :=
    sum_le_sum (fun i _ => H.row_volume_le (le_refl lo) upper i)
  have highVolume : (∑ i, (H.rowHits i center hi).length) ≤ V :=
    sum_le_sum (fun i _ => H.row_volume_le lower (le_refl hi) i)
  have first : t * (∑ i, (colors f (H.rowHits i lo center)).card) ≤ 2 * centerConstant * budget :=
    low.trans (enlarge lowPalette lowRows lowVolume)
  have second : t * (∑ i, (colors f (H.rowHits i center hi)).card) ≤ 2 * centerConstant * budget :=
    high.trans (enlarge highPalette highRows highVolume)
  have cover := sum_le_sum (s := univ) (fun i _ => H.center_row_colors lower upper i f)
  rw [sum_add_distrib] at cover
  have total := Nat.mul_le_mul_left t cover
  rw [Nat.mul_add] at total
  change _ ≤ 4 * centerConstant * budget
  calc
    _ ≤ _ := total
    _ ≤ (2 * centerConstant * budget) + (2 * centerConstant * budget) := Nat.add_le_add first second
    _ = _ := by ring

def centerScale (e : Nat) := ((4 * centerConstant) * e)^4 + ((4 * centerConstant) * e)^2

/-- A fixed interval on an actual destructive split branch has an
arbitrarily small physical-volume coefficient, with singleton own colors.
The center is a real key that survives to the end of the branch. -/
theorem center_absorb {lo hi center : Nat} (lower : lo ≤ center) (upper : center ≤ hi)
    (last : center ∈ H.tree (Fin.last n)) (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i, lo ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip lo hi (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i)
    (e : Nat) (positive : 1 ≤ e) :
    e * (∑ i, (colors f (H.rowHits i lo hi)).card) ≤
      centerScale e * ((palette (clip lo hi (H.tree 0)) f).card +
        (∑ i, H.positive i lo hi) + (∑ i, H.singleFee i lo hi) + 1) + ∑ i, (H.rowHits i lo hi).length := by
  let C := 4 * centerConstant
  let t := C * e
  let g := (palette (clip lo hi (H.tree 0)) f).card
  let q := (∑ i, H.positive i lo hi) + (∑ i, H.singleFee i lo hi)
  let V := ∑ i, (H.rowHits i lo hi).length
  let J := ∑ i, (colors f (H.rowHits i lo hi)).card
  have cp : 1 ≤ C := by dsimp [C, centerConstant]; omega
  have tp : 1 ≤ t := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.ne_of_gt cp) (Nat.ne_of_gt positive))
  have raw := H.center_cubic lower upper last f mono single t tp
  change (C * e) * J ≤ C * (t^4 * (g + 1) + t^2 * (q + 1) + V) at raw
  rw [Nat.mul_assoc] at raw
  have divided := Nat.le_of_mul_le_mul_left raw cp
  have first := Nat.mul_le_mul_left (t^4) (show g + 1 ≤ g + q + 1 by omega)
  have second := Nat.mul_le_mul_left (t^2) (show q + 1 ≤ g + q + 1 by omega)
  have finished : e * J ≤ (t^4 + t^2) * (g + q + 1) + V :=
    divided.trans (Nat.add_le_add_right ((Nat.add_le_add first second).trans_eq (by ring)) _)
  simpa only [centerScale,C,t,g,q,V,J,Nat.add_assoc] using finished

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.center_cubic
#print axioms SplaySplit.Perturbed.BranchTrace.center_absorb
