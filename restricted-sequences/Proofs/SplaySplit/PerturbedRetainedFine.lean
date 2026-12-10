import SplaySplit.PerturbedAtomCounts

/-! A complete retained-piece tariff on a literal recursive split plan.
The retained set is upper in the query tree. Its fork count is the only
coarse complexity parameter; its paths may be arbitrarily long. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe SplayLaminar.Packet Finset
open SplayLaminar.Preorder DequeSplay DequeSplay.StaticPath
noncomputable section
attribute [local instance] Classical.propDecidable

def initialAtomPalette (T : Tree) (R D : Finset Nat) (c : Nat) :=
  ((T.toKeyList.toFinset.filter (fun y => color D y = c)).image (color R)).card

namespace CompletePlan

theorem retained_atom_budget {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    (some : ∃ z ∈ R, z ∈ T) (c e : Nat) (positive : 1 ≤ e) :
    let D := (plan.skeleton bst).forkNames R
    e * plan.retainedAtom R D c ≤
      (BranchTrace.centerScale e + e) * initialAtomPalette T R D c +
        BranchTrace.centerScale e * (R.card + 1) +
        BranchTrace.centerScale e * plan.retainedAtomExtra R D c + plan.retainedAtomVolume R D c := by
  let D := (plan.skeleton bst).forkNames R
  let A := T.toKeyList.toFinset.filter (fun y => color D y = c)
  change e * plan.retainedAtom R D c ≤ _
  by_cases occupied : A.Nonempty
  · let lo := A.min' occupied
    let hi := A.max' occupied
    have lm := A.min'_mem occupied
    have hm := A.max'_mem occupied
    have lc : color D lo = c := (mem_filter.1 lm).2
    have hc : color D hi = c := (mem_filter.1 hm).2
    have span : ∀ y ∈ T, (lo ≤ y ∧ y ≤ hi) ↔ color D y = c := by
      intro y ym
      constructor
      · intro bounds
        exact le_antisymm ((color_mono D bounds.2).trans_eq hc) (lc ▸ color_mono D bounds.1)
      · intro col
        have member : y ∈ A := mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 ym), col⟩
        exact ⟨A.min'_le _ member, A.le_max' _ member⟩
    have non : ∃ y ∈ T, lo ≤ y ∧ y ≤ hi :=
      ⟨lo, mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 (mem_filter.1 lm).1),
        le_rfl, A.min'_le _ hm⟩
    have raw := plan.retained_atom_tariff bst closed some span non e positive
    have priceEq : ((plan.retainedRows R).map (Row.bandPrice (color R) lo hi)).sum =
        plan.retainedAtom R D c := by
      change _ = ((plan.retainedRows R).map (Row.atomPrice R D c)).sum
      congr 1
      apply List.map_congr_left
      intro row member
      have actual := (List.mem_filter.1 member).1
      exact row.band_atom_price (fun _ ym => plan.row_key actual ym) R span
    have volumeEq : ((plan.retainedRows R).map (Row.bandVolume lo hi)).sum =
        plan.retainedAtomVolume R D c := by
      change _ = ((plan.retainedRows R).map (Row.atomVolume D c)).sum
      congr 1
      apply List.map_congr_left
      intro row member
      have actual := (List.mem_filter.1 member).1
      exact row.band_atom_volume (plan.physical bst row actual).1
        (fun _ ym => plan.row_key actual ym) span
    have feeEq : ((plan.retainedRows R).map (Row.bandExtra lo hi)).sum =
        plan.retainedAtomExtra R D c := by
      change _ = ((plan.retainedRows R).map (Row.atomExtra D c)).sum
      congr 1
      apply List.map_congr_left
      intro row member
      have actual := (List.mem_filter.mp member).1
      exact row.band_atom_extra (fun _ ym => plan.row_key actual ym) span
    change e * (((plan.retainedRows R).map (Row.bandPrice (color R) lo hi)).sum) ≤
      BranchTrace.centerScale e * ((palette (clip lo hi T) (color R)).card + R.card + 1) +
        BranchTrace.centerScale e * (((plan.retainedRows R).map (Row.bandExtra lo hi)).sum) +
        (((plan.retainedRows R).map (Row.bandVolume lo hi)).sum) +
          e * (palette (clip lo hi T) (color R)).card at raw
    rw [priceEq, volumeEq, feeEq, palette_atom_keys bst R span] at raw
    calc
      _ ≤ _ := raw
      _ = _ := by dsimp only [initialAtomPalette]; ring
  · have empty : A = ∅ := not_nonempty_iff_eq_empty.1 occupied
    have zeroRow : ∀ row ∈ plan.retainedRows R, row.atomPrice R D c = 0 := by
      intro row member
      have actual := (List.mem_filter.1 member).1
      have sub := row.atomKeys_subset (fun _ ym => plan.row_key actual ym) D c
      have keysEmpty : row.atomKeys D c = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro y ym
        have bad : y ∈ A := sub ym
        rw [empty] at bad
        exact notMem_empty y bad
      simp only [Row.atomPrice, keysEmpty, image_empty, card_empty]
    have maps : (plan.retainedRows R).map (Row.atomPrice R D c) =
        (plan.retainedRows R).map (fun _ => 0) := List.map_congr_left zeroRow
    have zero : plan.retainedAtom R D c = 0 := by
      unfold retainedAtom
      rw [maps]
      simp
    rw [zero, Nat.mul_zero]
    exact Nat.zero_le _

/-- Fine contacts on a nonempty upper retained piece are controlled by
its actual retained population, its fork count, and coefficient-one
physical volume. This is a complete same-plan local theorem. -/
theorem retained_fine_tariff {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    (some : ∃ z ∈ R, z ∈ T) (e : Nat) (positive : 1 ≤ e) :
    e * plan.retainedFine R ≤
      (BranchTrace.centerScale e + e) * (4 * ((plan.skeleton bst).forkNames R).card + 5) * R.card +
        BranchTrace.centerScale e * plan.retainedExtra R + plan.retainedVolume R := by
  let D := (plan.skeleton bst).forkNames R
  let C := BranchTrace.centerScale e
  let r := R.card
  let b := D.card
  have sub : D ⊆ R := (plan.skeleton bst).forkNames_subset R
  have summed := sum_le_sum (s := Execution.atoms D) (fun c _ =>
    plan.retained_atom_budget bst closed some c e positive)
  simp only [←mul_sum, sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at summed
  have total : e * plan.retainedFine R ≤
      (C + e) * (∑ c ∈ Execution.atoms D, initialAtomPalette T R D c) +
        (2 * b + 1) * (C * (r + 1)) + C * plan.retainedExtra R + plan.retainedVolume R := by
    change e * (∑ c ∈ Execution.atoms D, plan.retainedAtom R D c) ≤
      (C + e) * (∑ c ∈ Execution.atoms D, initialAtomPalette T R D c) +
        C * ((Execution.atoms D).card * r + (Execution.atoms D).card * 1) +
          C * (∑ c ∈ Execution.atoms D, plan.retainedAtomExtra R D c) +
          (∑ c ∈ Execution.atoms D, plan.retainedAtomVolume R D c) at summed
    rw [plan.retained_atoms R D sub, plan.retained_atom_volumes R D] at summed
    have count : (Execution.atoms D).card = 2 * b + 1 := card_range _
    rw [count] at summed
    have exception := Nat.mul_le_mul_left C (plan.retained_atom_extras R D)
    ring_nf at summed exception ⊢
    omega
  have paletteSum : (∑ c ∈ Execution.atoms D, initialAtomPalette T R D c) ≤ 2 * r + 1 := by
    have exactSum := Execution.refined_palette sub T.toKeyList.toFinset
    change (∑ c ∈ Execution.atoms D, initialAtomPalette T R D c) = _ at exactSum
    rw [exactSum]
    have small : T.toKeyList.toFinset.image (color R) ⊆ range (2 * r + 1) := by
      intro col member
      obtain ⟨y, _, rfl⟩ := mem_image.1 member
      exact mem_range.2 (color_live R y)
    exact (card_le_card small).trans_eq (card_range _)
  have nonempty : 1 ≤ r := by
    obtain ⟨z, zr, _⟩ := some
    exact card_pos.2 ⟨z, zr⟩
  have combin : 2 * r + 1 + (2 * b + 1) * (r + 1) ≤ (4 * b + 5) * r := by
    have scale := Nat.mul_le_mul_left (2 * b + 2) nonempty
    nlinarith
  have fee : (2 * b + 1) * (C * (r + 1)) ≤ (C + e) * ((2 * b + 1) * (r + 1)) := by
    calc
      _ = C * ((2 * b + 1) * (r + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right C e)
  have price := total.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left (C + e) paletteSum) fee) (C * plan.retainedExtra R)) _)
  change e * plan.retainedFine R ≤ (C + e) * (4 * b + 5) * r +
    C * plan.retainedExtra R + plan.retainedVolume R
  calc
    _ ≤ _ := price
    _ = (C + e) * (2 * r + 1 + (2 * b + 1) * (r + 1)) +
        C * plan.retainedExtra R + plan.retainedVolume R := by ring
    _ ≤ (C + e) * ((4 * b + 5) * r) + C * plan.retainedExtra R + plan.retainedVolume R :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (C + e) combin) _) _
    _ = _ := by ring

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.retained_atom_budget
#print axioms SplaySplit.Perturbed.CompletePlan.retained_fine_tariff
