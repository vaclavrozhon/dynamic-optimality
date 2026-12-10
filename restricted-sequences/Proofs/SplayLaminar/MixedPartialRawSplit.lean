import SplayLaminar.MixedPartialRawSites

/-! An actual target whose projected rank lies in its receiver top can
cross that top's entrance only once. The number of distinct such targets
is bounded by the original static search footprint. -/
namespace SplayLaminar.Mixed.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder (request_in color color_mono whole_convex)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner_spec owner_eq typed)
open SplayLaminar.Mixed.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E:PartialExecution}

theorem retained_card (E:PartialExecution) : E.retainedSites.card ≤ E.footprint.card := by
  apply card_le_card_of_injOn RawLoss.name (fun s _=>s.in_support)
  intro s sm t tm nm
  obtain ⟨sd,so⟩:=(mem_filter.1 sm).2
  obtain ⟨td,to'⟩:=(mem_filter.1 tm).2
  have ns:s.projected=t.projected:=congrArg (E.project s.positive) nm
  let H:=E.skeleton
  have bs:=by_root H ((trees H).owner_mem s.receipt)
  have bt:=by_root H ((trees H).owner_mem t.receipt)
  have sb:=owner_eq H.inputBST ⟨bs.1,so⟩
  have tb:=owner_eq H.inputBST ⟨bt.1,to'⟩
  have same:s.destination=t.destination :=
    bs.2.symm.trans ((congrArg Piece.name (sb.symm.trans ((congrArg (SplayLaminar.Preorder.Retained.Geometric.owner H.input) ns).trans tb))).trans bt.2)
  have S:=branch_cross_of_rows H s.next.lt s.project_at_donor s.project_at_receipt sd
  have T:=branch_cross_of_rows H t.next.lt t.project_at_donor t.project_at_receipt td
  have sp:s.donor.val < (layout H).cut s.destination:=S.2.2.2.1
  have sq:(layout H).cut s.destination ≤ s.receipt.val:=S.2.2.2.2
  have tp:t.donor.val < (layout H).cut t.destination:=T.2.2.2.1
  have tq:(layout H).cut t.destination ≤ t.receipt.val:=T.2.2.2.2
  exact RawLoss.snapshot_injective nm sp sq (same.symm ▸ tp) (same.symm ▸ tq)

theorem raw_partition (E:PartialExecution) :
    (∑j:Fin E.dates,(E.lossReceipts j).card) ≤ E.localSites.card+E.retainedSites.card+E.extSites.card := by
  have sub:(univ:Finset E.RawLoss)⊆(E.localSites∪E.retainedSites)∪E.extSites:=by
    intro s _
    by_cases eq:s.roster=s.destination
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _,eq⟩))
    by_cases own:s.projected∈(SplayLaminar.Preorder.Retained.Geometric.owner E.input s.destination).top
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _,eq,own⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,eq,own⟩)
  rw [←E.rawLosses_card,←Fintype.card_coe,←card_univ]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

#print axioms retained_card
#print axioms raw_partition
end
end SplayLaminar.Mixed.PartialExecution.Retained
