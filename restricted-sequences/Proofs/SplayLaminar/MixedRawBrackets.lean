import SplayLaminar.MixedRawGeometry
import SplayLaminar.MixedLossPieceBracket

/-! The old row is literal, so both true tip hits are simultaneous.
Any earlier true hit on the sleeping target is safe to bill at most once. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (request_in color)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all Owns owner_spec owner_eq typed)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H:Execution}

def rawWins (H:Execution) : Finset (Nat×H.RawLoss) :=
  ((range H.dates) ×ˢ extSites H).filter (fun e=>∃g:Fin H.dates,g.val=e.1 ∧
    (layout H).owner g=roster e.2 ∧ e.2.name∈(H.atDate g.val).hits)

private def seenSites (H:Execution) := (range H.dates).biUnion (fun t=>(H.atDate t).hits.toFinset.image (fun y=>(t,y)))

private theorem seenSites_volume (H:Execution) : (seenSites H).card≤H.rowCost H.allRows := by
  apply Finset.card_biUnion_le.trans
  apply sum_le_sum
  exact fun i _=>card_image_le.trans (List.toFinset_card_le _)

theorem wins_price (H:Execution) : (rawWins H).card≤H.rowCost H.allRows := by
  apply le_trans (b:=(seenSites H).card) _ (seenSites_volume H)
  apply card_le_card_of_injOn (fun e:Nat×H.RawLoss=>(e.1,e.2.name))
  · intro e em
    obtain ⟨mem,g,gv,_,seen⟩:=mem_filter.1 em
    exact mem_biUnion.2 ⟨e.1,(mem_product.1 mem).1,mem_image_of_mem _ (List.mem_toFinset.2 (gv ▸ seen))⟩
  · intro e em v vm eq
    obtain ⟨mem,g,gv,ga,_⟩:=mem_filter.1 em
    obtain ⟨vm,d,dv,da,_⟩:=mem_filter.1 vm
    have old:=congrArg Prod.fst eq
    have nm:=congrArg Prod.snd eq
    change e.1=v.1 at old
    change e.2.name=v.2.name at nm
    have same : g=d := Fin.ext (gv.trans (old.trans dv.symm))
    have own:=ga.symm.trans ((congrArg (layout H).owner same).trans da)
    have branchEq : outgoing e.2=outgoing v.2 := by unfold outgoing; rw [own,nm]
    have I:=crossing_entry (external_of_mem (mem_product.1 mem).2)
    have J:=crossing_entry (external_of_mem (mem_product.1 vm).2)
    rw [←branchEq] at J
    exact Prod.ext old (RawLoss.snapshot_injective nm I.1 I.2 J.1 J.2)

theorem return_unique {s t:H.RawLoss}
    (sOff:s.name∉(owner H.input (destination s)).top)
    (tOff:t.name∉(owner H.input (destination t)).top)
    (don:s.donor=t.donor) (same:receiving s=receiving t) (side:leftReturn s=leftReturn t) : s=t := by
  have I:=(branch_spec H s.receipt (fresh_at_receipt s)).resolve_left sOff
  have J:=(branch_spec H t.receipt (fresh_at_receipt t)).resolve_left tOff
  have sn : s.name∈(layout H).inside (receiving t) := same ▸ I.2.2.1
  have tn : t.name∈(layout H).inside (receiving s) := same ▸ J.2.2.1
  rcases I.2.2.2.2 with i|i <;> rcases J.2.2.2.2 with j|j
  · exact RawLoss.side_injective (h:=min s.name t.name) don (.inl ⟨by have := i _ I.2.2.1;have:=i _ tn;omega,
      by have:=j _ sn;have:=j _ J.2.2.1;omega,min_le_left _ _,min_le_right _ _⟩)
  · have left:leftReturn s=true:=decide_eq_true (i _ I.2.2.1)
    have right:leftReturn t=false:=decide_eq_false (not_lt_of_gt (j _ J.2.2.1))
    simp [left,right] at side
  · have left:leftReturn s=false:=decide_eq_false (not_lt_of_gt (i _ I.2.2.1))
    have right:leftReturn t=true:=decide_eq_true (j _ J.2.2.1)
    simp [left,right] at side
  · exact RawLoss.side_injective (h:=max s.name t.name) don (.inr ⟨le_max_left _ _,le_max_right _ _,
      by have:=i _ I.2.2.1;have:=i _ tn;omega,by have:=j _ sn;have:=j _ J.2.2.1;omega⟩)

theorem external_estimate (H:Execution) (q:Nat) (pos:0<q) :
    q*(extSites H).card ≤
      2*q*((extSites H).image (fun s=>(rawGroup s,s.donor.val))).card +
      2*(q*q)*((extSites H).image (fun s=>(rawGroup s,receiving s))).card +
      H.rowCost H.allRows := by
  apply le_trans _ (Nat.add_le_add_left (wins_price H) _)
  apply SplayLossRuns.group_sites (extSites H) (rawWins H) rawGroup (fun s=>s.donor.val)
    RawLoss.name receiving _ (external_order H) _ _ q pos
  · exact fun i im j jm g nm=>congrArg receiving (equal_name im jm g nm)
  · intro i im j jm g row col
    exact return_unique (external_of_mem im).2 (external_of_mem jm).2 (Fin.ext row) col
      (congrArg (fun v:Nat×Nat×Bool=>v.2.2) g)
  · intro i im j jm k km v vm gI gK gV rI rK _ early left right
    have ee:=external_of_mem im
    have ev:=external_of_mem vm
    have dI:=issuing_daughter ee
    have dK:=issuing_daughter (external_of_mem km)
    have oi:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gI
    have ok:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gK
    have ov:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gV
    change outgoing i=outgoing j at oi
    change outgoing k=outgoing j at ok
    change outgoing v=outgoing j at ov
    have jC:=oi ▸ dI.1
    let e : Fin H.dates:=⟨(layout H).cut (outgoing j),(trees H).entry jC⟩
    have vint:v.donor<e:=by
      change v.donor.val < (layout H).cut (outgoing j)
      rw [←ov];exact (crossing_entry ev).1
    obtain ⟨T,U,amb,part,memb⟩:=(trees H).piece ((trees H).owner_mem j.donor)
    have sameI : i.donor=j.donor:=Fin.ext rI
    have sameK : k.donor=j.donor:=Fin.ext rK
    have jI:=sameI ▸ i.next.first
    have jK:=sameK ▸ k.next.first
    have jMem:=(memb j.donor).1 rfl
    have iD:=oi ▸ dI.2.2.1
    have kD:=ok ▸ dK.2.2.1
    obtain ⟨g,lo,hi,_,win⟩:=H.bracket_in_piece amb part (entry:=e) jMem jMem
      (k:=v.donor) (by simpa using early) vint jI jK v.next.first
      ((trees H).ambient jC iD) ((trees H).ambient jC kD) left right
    have gj:g=j.donor:=le_antisymm (by simpa using hi) (by simpa using lo)
    subst g
    apply mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 j.donor.isLt,vm⟩,?_⟩
    exact ⟨j.donor,rfl,(congrArg (fun z:Nat×Nat×Bool=>z.1) gV).symm,win.1⟩

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.external_estimate
