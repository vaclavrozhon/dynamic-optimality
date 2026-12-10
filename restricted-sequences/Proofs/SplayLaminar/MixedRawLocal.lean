import SplayLaminar.MixedRawPrices

/-! Losses returning to their own piece use its two shore ports.
A cross-piece receipt on a retained key is unique for that key. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (request_in color)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all Owns owner_spec owner_eq typed)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H:Execution}

def localSites (H:Execution) := (univ:Finset H.RawLoss).filter (fun s=>roster s=destination s)
def retainedSites (H:Execution) := (univ:Finset H.RawLoss).filter
  (fun s=>roster s≠destination s ∧ s.name∈(owner H.input (destination s)).top)

theorem local_card (H:Execution) : (localSites H).card≤2*((all H.input).map (fine H)).sum := by
  apply le_trans _ (signedPorts_card H)
  apply card_le_card_of_injOn fineBill (fun s _=>paid_port s)
  intro s sm t tm bill
  have sL:roster s=destination s:=(mem_filter.1 sm).2
  have tL:roster t=destination t:=(mem_filter.1 tm).2
  have D:s.donor=t.donor:=Fin.ext (congrArg (fun z:(Nat×Nat)×Bool=>z.1.1) bill)
  have A:roster s=roster t:=congrArg (layout H).owner D
  have colorEq:=congrArg (fun z:(Nat×Nat)×Bool=>z.1.2) bill
  change color (Preorder.Retained.keys (owner H.input (roster s)).top) s.name =
    color (Preorder.Retained.keys (owner H.input (roster t)).top) t.name at colorEq
  rw [←A] at colorEq
  by_cases sO:s.name∈(owner H.input (roster s)).top
  · exact RawLoss.donor_name_injective D ((own_color (keys_mem.2 sO)).1 colorEq)
  by_cases tO:t.name∈(owner H.input (roster t)).top
  · have tactual:t.name∈(owner H.input (roster s)).top:=A ▸ tO
    exact RawLoss.donor_name_injective D ((own_color (keys_mem.2 tactual)).1 colorEq.symm).symm
  have eqC:outgoing s=outgoing t:=(branch_color H s.donor t.donor A s.name_at_donor t.name_at_donor sO tO).1 colorEq
  have dest:receiving s=receiving t:=by simpa only [receiving,outgoing,sL,tL] using eqC
  exact return_unique (sL ▸ sO) (tL ▸ tO) D dest (congrArg (fun z:(Nat×Nat)×Bool=>z.2) bill)

theorem retained_card (H:Execution) : (retainedSites H).card≤H.dates := by
  rw [←card_range H.dates]
  let f:=fun s:H.RawLoss=>keyDate H s.name
  have date (s:H.RawLoss) := date_spec H (H.on_input s.donor.isLt s.next.first)
  apply card_le_card_of_injOn f (fun s _=>mem_range.2 (date s).1)
  intro s sm t tm eq
  have nm:s.name=t.name:=(date s).2.symm.trans ((congrArg (fun i=>(H.row i).key) eq).trans (date t).2)
  obtain ⟨sd,so⟩:=(mem_filter.1 sm).2
  obtain ⟨td,to'⟩:=(mem_filter.1 tm).2
  have bs:=by_root H ((trees H).owner_mem s.receipt)
  have bt:=by_root H ((trees H).owner_mem t.receipt)
  have sb:=owner_eq H.inputBST ⟨bs.1,so⟩
  have tb:=owner_eq H.inputBST ⟨bt.1,to'⟩
  have same : destination s=destination t:=by
    exact bs.2.symm.trans ((congrArg Piece.name (sb.symm.trans ((congrArg (owner H.input) nm).trans tb))).trans bt.2)
  have S:=branch_cross H s sd
  have T:=branch_cross H t td
  change _ ∧ _ ∧ (layout H).cut (destination t) ≤ t.receipt.val ∧ t.donor.val < (layout H).cut (destination t) at T
  rw [←same] at T
  exact RawLoss.snapshot_injective nm S.2.2.2 S.2.2.1 T.2.2.2 T.2.2.1

theorem raw_partition (H:Execution) :
    (∑j:Fin H.dates,(H.lossReceipts j).card) ≤
      (localSites H).card+(retainedSites H).card+(extSites H).card := by
  have cover : (univ:Finset H.RawLoss) ⊆ (localSites H∪retainedSites H)∪extSites H := by
    intro s _
    by_cases eq:roster s=destination s
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _,eq⟩))
    by_cases inside:s.name∈(owner H.input (destination s)).top
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _,eq,inside⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,eq,inside⟩)
  have card : (univ:Finset H.RawLoss).card=∑j:Fin H.dates,(H.lossReceipts j).card := by
    rw [←H.rawLosses_card,card_univ,Fintype.card_coe]
  rw [←card]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.local_card
