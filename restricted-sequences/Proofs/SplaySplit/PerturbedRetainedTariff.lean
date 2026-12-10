import SplaySplit.PerturbedRetainedSpine
import SplaySplit.PerturbedRowBand

/-! The centered physical tariff on a retained interval. All retained
contacts in the interval must be in components containing one retained
center. The static atom-center theorem supplies precisely this premise. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe SplayLaminar.Packet Finset
open SplayLaminar.Preorder DequeSplay DequeSplay.StaticPath
noncomputable section
attribute [local instance] Classical.propDecidable

namespace CompletePlan

theorem retained_interval_tariff {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    {lo hi center : Nat} (lower : lo ≤ center) (upper : center ≤ hi)
    (has : center ∈ T) (kept : center ∈ R)
    (supported : ∀ row ∈ plan.rows, row.source ∈ R →
      ∀ y ∈ row.bandHits lo hi, center ∈ row.tree)
    (e : Nat) (positive : 1 ≤ e) :
    e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
      (Row.bandPrice (color R) lo hi)).sum) ≤
      BranchTrace.centerScale e * ((palette (clip lo hi T) (color R)).card + R.card + 1) +
        BranchTrace.centerScale e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
          (Row.bandExtra lo hi)).sum) +
        (((plan.rows.filter (fun row => decide (row.source ∈ R))).map
          (Row.bandVolume lo hi)).sum) + e * (palette (clip lo hi T) (color R)).card := by
  let price := Row.bandPrice (color R) lo hi
  let volume := Row.bandVolume lo hi
  let fee := Row.bandExtra lo hi
  let G := (palette (clip lo hi T) (color R)).card
  have colorSupported : ∀ row ∈ plan.rows, row.source ∈ R → 0 < price row → center ∈ row.tree := by
    intro row member keep pos
    obtain ⟨y, ym⟩ := Row.bandPrice_positive pos
    exact supported row member keep y ym
  have volumeSupported : ∀ row ∈ plan.rows, row.source ∈ R → 0 < volume row → center ∈ row.tree := by
    intro row member keep pos
    obtain ⟨y, ym⟩ := Row.bandVolume_positive pos
    exact supported row member keep y ym
  have feeSupported : ∀ row ∈ plan.rows, row.source ∈ R → 0 < fee row → center ∈ row.tree := by
    intro row member keep pos
    obtain ⟨y,ym⟩ := Row.bandExtra_positive pos
    exact supported row member keep y ym
  have feeSum := plan.retained_spine_sum bst closed kept has fee feeSupported
  have colorSum := plan.retained_spine_sum bst closed kept has price colorSupported
  have volumeSum := plan.retained_spine_sum bst closed kept has volume volumeSupported
  obtain ⟨n, H, start, recorded, finish, survive⟩ := plan.branch bst has
  have queryKept (i : Fin n) : H.query i ∈ R := by
    have member : (⟨H.tree i.castSucc, H.query i,H.packing i⟩ : Row) ∈ H.physicalRows :=
      List.mem_ofFn.2 ⟨i, rfl⟩
    rw [recorded] at member
    exact plan.spine_sources_retained bst closed kept has member
  have rowsBound : n ≤ R.card := by
    have sub : (univ.image H.query) ⊆ R := by
      intro y ym
      obtain ⟨i, _, rfl⟩ := mem_image.1 ym
      exact queryKept i
    have bill := card_le_card sub
    rw [card_image_of_injective _ H.injective] at bill
    simpa only [card_univ, Fintype.card_fin] using bill
  have single : ∀ i : Fin n, lo ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip lo hi (H.tree 0)).inorder,
        color R y = color R (H.query i) → y = H.query i := by
    intro i _ _ y _ same
    rcases lt_trichotomy y (H.query i) with below | equal | above
    · exact ((color_strict below (.inr (queryKept i))).ne same).elim
    · exact equal
    · exact ((color_strict above (.inl (queryKept i))).ne same.symm).elim
  have raw := H.center_absorb lower upper survive (color R) (color_mono R) single e positive
  rw [start] at raw
  have positiveBound : (∑ i : Fin n, H.positive i lo hi) ≤ n := by
    calc
      _ ≤ ∑ _i : Fin n, 1 := sum_le_sum (by
        intro i _
        dsimp only [BranchTrace.positive]
        split <;> omega)
      _ = n := by simp
  have enlarge : G + (∑ i : Fin n, H.positive i lo hi) +
      (∑ i : Fin n, H.singleFee i lo hi) + 1 ≤
      G + R.card + 1 + (∑ i : Fin n, H.singleFee i lo hi) := by
    omega
  have rawLarge := raw.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left (BranchTrace.centerScale e) enlarge) _)
  have prices : (plan.spineRows center |>.map price).sum =
      ∑ i : Fin n, (colors (color R) (H.rowHits i lo hi)).card := by
    rw [←recorded, H.physicalRows_sum]
    rfl
  have volumes : (plan.spineRows center |>.map volume).sum =
      ∑ i : Fin n, (H.rowHits i lo hi).length := by
    rw [←recorded, H.physicalRows_sum]
    rfl
  have fees : (plan.spineRows center |>.map fee).sum =
      ∑ i : Fin n, H.singleFee i lo hi := by
    rw [←recorded,H.physicalRows_sum]
    rfl
  rw [←prices, ←volumes, ←fees] at rawLarge
  have feeBound : (plan.spineRows center |>.map fee).sum ≤
      (((plan.rows.filter (fun row => decide (row.source ∈ R))).map fee).sum) := by
    rw [feeSum]
    omega
  have feePrice := Nat.mul_le_mul_left (BranchTrace.centerScale e) feeBound
  have rawPaid : e * (plan.spineRows center |>.map price).sum ≤
      BranchTrace.centerScale e * (G + R.card + 1) +
        BranchTrace.centerScale e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map fee).sum) +
          (plan.spineRows center |>.map volume).sum := by
    rw [Nat.mul_add] at rawLarge
    exact rawLarge.trans (Nat.add_le_add_right (Nat.add_le_add_left feePrice _) _)
  have finalMember : (⟨plan.terminal center, center,plan.terminalPacking center⟩ : Row) ∈ plan.rows := by
    have live : (⟨plan.terminal center, center,plan.terminalPacking center⟩ : Row) ∈
        plan.rows.filter (fun row => decide (center ∈ row.tree)) := by
      rw [plan.live_rows bst has]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    exact (List.mem_filter.1 live).1
  have last : price ⟨plan.terminal center, center,plan.terminalPacking center⟩ ≤ G :=
    Row.band_palette bst _ (fun _ ym => plan.row_key finalMember ym) lo hi (color R)
  have lastPrice := Nat.mul_le_mul_left e last
  change e * _ ≤ BranchTrace.centerScale e * (G + R.card + 1) +
    BranchTrace.centerScale e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map fee).sum) + _ + e * G
  rw [colorSum, Nat.mul_add]
  calc
    _ ≤ (BranchTrace.centerScale e * (G + R.card + 1) +
        BranchTrace.centerScale e * (((plan.rows.filter (fun row => decide (row.source ∈ R))).map fee).sum) +
        (plan.spineRows center |>.map volume).sum) + e * G :=
      Nat.add_le_add rawPaid lastPrice
    _ ≤ _ := by rw [volumeSum]; omega

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.retained_interval_tariff
