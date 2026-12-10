import SplaySplit.PerturbedRawPrices

/-! The two nonexternal bills. Same-piece returns use actual fine
ports and one loss per shore; cross-piece retained targets are unique
at the entry of their own piece. Together with extSites these cover
the entire native loss-receipt set. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
namespace RawCalendar
variable {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)

def localSites := (univ : Finset (LossSite plan.rows.get)).filter
  (fun s => roster plan bst s = destination plan bst s)

def retainedSites := (univ : Finset (LossSite plan.rows.get)).filter
  (fun s => roster plan bst s ≠ destination plan bst s ∧
    s.target ∈ (owner plan.queryTree (destination plan bst s)).top)

theorem local_card : (localSites plan bst).card ≤ 2 * plan.geometricFine := by
  apply le_trans _ (signedPorts_card plan)
  apply card_le_card_of_injOn (fineBill plan bst) (fun s _ => paid_port plan bst s)
  intro s sm t tm bill
  have sLocal : roster plan bst s = destination plan bst s := (mem_filter.1 sm).2
  have tLocal : roster plan bst t = destination plan bst t := (mem_filter.1 tm).2
  have donor : s.donor = t.donor := source_date_injective plan bst
    (congrArg (fun port : (Nat × Nat) × Bool => port.1.1) bill)
  have own : roster plan bst s = roster plan bst t := congrArg (plan.calendar bst).owner donor
  have palette := congrArg (fun port : (Nat × Nat) × Bool => port.1.2) bill
  change color (keys (owner plan.queryTree (roster plan bst s)).top) s.target =
    color (keys (owner plan.queryTree (roster plan bst t)).top) t.target at palette
  rw [←own] at palette
  by_cases sOwn : s.target ∈ (owner plan.queryTree (roster plan bst s)).top
  · exact LossSite.eq_of_donor_target donor ((own_color (keys_mem.2 sOwn)).1 palette)
  by_cases tOwn : t.target ∈ (owner plan.queryTree (roster plan bst t)).top
  · have inS : t.target ∈ (owner plan.queryTree (roster plan bst s)).top := own ▸ tOwn
    exact LossSite.eq_of_donor_target donor ((own_color (keys_mem.2 inS)).1 palette.symm).symm
  have daughter : outgoing plan bst s = outgoing plan bst t :=
    (branch_color_of_member (plan.skeleton bst) (plan.skeletonDate bst s.donor)
      (plan.skeletonDate bst t.donor) own (donor_member plan bst s) (donor_member plan bst t)
      sOwn tOwn).1 palette
  have destination : receiving plan bst s = receiving plan bst t := by
    simpa only [receiving, outgoing, sLocal, tLocal] using daughter
  exact return_unique plan bst (sLocal ▸ sOwn) (tLocal ▸ tOwn) donor destination
    (congrArg (fun port : (Nat × Nat) × Bool => port.2) bill)

theorem retained_card : (retainedSites plan bst).card ≤ T.num_nodes := by
  have population : T.toKeyList.toFinset.card = T.num_nodes := by
    rw [List.toFinset_card_of_nodup ((IsBST_iff_toKeyList_sorted T).1 bst).nodup,
      ←num_nodes_eq_length_toKeyList]
  rw [←population]
  apply card_le_card_of_injOn LossSite.target
  · intro s _
    exact List.mem_toFinset.2 (mem_iff_mem_toKeyList.1
      (plan.row_key (List.get_mem _ _) (visited_mem (List.mem_toFinset.1 s.contact.first))))
  · intro s sm t tm target
    let H := plan.skeleton bst
    obtain ⟨differentS, inS⟩ := (mem_filter.1 sm).2
    obtain ⟨differentT, inT⟩ := (mem_filter.1 tm).2
    have bs := by_root H ((trees H).owner_mem (plan.skeletonDate bst s.receiver))
    have bt := by_root H ((trees H).owner_mem (plan.skeletonDate bst t.receiver))
    have sb := owner_eq H.inputBST ⟨bs.1, inS⟩
    have tb := owner_eq H.inputBST ⟨bt.1, inT⟩
    have same : destination plan bst s = destination plan bst t :=
      bs.2.symm.trans ((congrArg Piece.name (sb.symm.trans
        ((congrArg (owner H.input) target).trans tb))).trans bt.2)
    have first := branch_cross plan bst s differentS
    have second := branch_cross plan bst t differentT
    rw [←same] at second
    exact LossSite.eq_at_cut target first.2.2.2.1 first.2.2.2.2 second.2.2.2.1 second.2.2.2.2

theorem raw_partition : plan.lossCount ≤
    (localSites plan bst).card + (retainedSites plan bst).card + (extSites plan bst).card := by
  have cover : (univ : Finset (LossSite plan.rows.get)) ⊆
      (localSites plan bst ∪ retainedSites plan bst) ∪ extSites plan bst := by
    intro s _
    by_cases same : roster plan bst s = destination plan bst s
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, same⟩))
    by_cases inside : s.target ∈ (owner plan.queryTree (destination plan bst s)).top
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, same, inside⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, same, inside⟩)
  have count : (univ : Finset (LossSite plan.rows.get)).card = plan.lossCount := by
    rw [card_univ, Fintype.card_coe]
    rfl
  rw [←count]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end RawCalendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.RawCalendar.local_card
#print axioms SplaySplit.Perturbed.RawCalendar.retained_card
#print axioms SplaySplit.Perturbed.RawCalendar.raw_partition
