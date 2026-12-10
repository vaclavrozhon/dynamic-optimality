import SplayLaminar.MixedPartialGeometry
import SplayLaminar.MixedPartialBracket
import SplayLaminar.LossGroupSites

namespace SplayLaminar.Mixed.PartialExecution.RawLoss
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder (request_in color color_mono whole_convex)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner_spec owner_eq typed)
open SplayLaminar.Mixed.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E:PartialExecution}

def rawWins (E:PartialExecution) : Finset (Nat×E.RawLoss) :=
  ((range E.dates) ×ˢ E.extSites).filter (fun e=>∃g:Fin E.dates,g.val=e.1 ∧
    (layout E.skeleton).owner g=e.2.roster ∧ e.2.name∈E.truePath g)

private def allHits (E:PartialExecution) : Finset (Nat×Nat) :=
  univ.biUnion (fun i:Fin E.dates=>(E.truePath i).toFinset.image (fun y=>(i.val,y)))

private theorem allHits_bound (E:PartialExecution) : (allHits E).card ≤ E.visits :=
  card_biUnion_le.trans (sum_le_sum (fun i _=>card_image_le.trans (List.toFinset_card_le _)))

theorem wins_price (E:PartialExecution) : (rawWins E).card≤E.visits := by
  apply le_trans _ (allHits_bound E)
  apply card_le_card_of_injOn (fun e:Nat×E.RawLoss=>(e.1,e.2.name))
  · intro e em
    obtain ⟨_,g,gv,_,seen⟩:=mem_filter.1 em
    exact mem_biUnion.2 ⟨g,mem_univ _,mem_image.2 ⟨_,List.mem_toFinset.2 seen,Prod.ext gv rfl⟩⟩
  · intro e em v vm eq
    obtain ⟨mem,g,gv,ga,_⟩:=mem_filter.1 em
    obtain ⟨vm,d,dv,da,_⟩:=mem_filter.1 vm
    have old:=congrArg Prod.fst eq
    have nm:=congrArg Prod.snd eq
    change e.1=v.1 at old
    change e.2.name=v.2.name at nm
    have same : g=d := Fin.ext (gv.trans (old.trans dv.symm))
    have own:=ga.symm.trans ((congrArg (layout E.skeleton).owner same).trans da)
    have branchEq : e.2.outgoing=v.2.outgoing := by
      change branch E.skeleton e.2.roster (E.project e.2.positive e.2.name)=
        branch E.skeleton v.2.roster (E.project v.2.positive v.2.name)
      rw [own,nm]
    have I:=crossing_entry (external_of_mem (mem_product.1 mem).2)
    have J:=crossing_entry (external_of_mem (mem_product.1 vm).2)
    rw [←branchEq] at J
    exact Prod.ext old (snapshot_injective nm I.1 I.2 J.1 J.2)

theorem return_unique {s t:E.RawLoss} (sm:s∈E.extSites) (tm:t∈E.extSites)
    (don:s.donor=t.donor) (same:s.receiving=t.receiving) (side:s.leftReturn=t.leftReturn) : s=t := by
  have I:=receiving_daughter (external_of_mem sm)
  have J:=receiving_daughter (external_of_mem tm)
  have sn : s.projected∈(layout E.skeleton).inside t.receiving := same ▸ I.2.2.1
  have tn : t.projected∈(layout E.skeleton).inside s.receiving := same ▸ J.2.2.1
  have ix:=return_shore (external_of_mem sm) I.2.2.1
  have iy:=return_shore (external_of_mem sm) tn
  have jx:=return_shore (external_of_mem tm) sn
  have jy:=return_shore (external_of_mem tm) J.2.2.1
  have nt:E.Recontact s.donor t.receipt t.name:=don ▸ t.next
  have lt':E.Lost s.donor t.name:=don ▸ t.lost
  apply donor_name_injective don
  cases o:s.leftReturn with
  | false =>
    have tr:=side.symm.trans o
    exact s.next.same_outer_side (h:=max s.name t.name) nt s.lost lt' (.inr
      ⟨le_max_left ..,le_max_right ..,max_le (ix.2 o).le (iy.2 o).le,max_le (jx.2 tr).le (jy.2 tr).le⟩)
  | true =>
    have tr:=side.symm.trans o
    exact s.next.same_outer_side (h:=min s.name t.name) nt s.lost lt' (.inl
      ⟨le_min (ix.1 o).le (iy.1 o).le,le_min (jx.1 tr).le (jy.1 tr).le,min_le_left ..,min_le_right ..⟩)

theorem external_estimate (E:PartialExecution) (nonempty:0<E.dates) (q:Nat) (pos:0<q) :
    q*E.extSites.card ≤ 2*q*(E.extSites.image (fun s=>(rawGroup s,s.donor.val))).card +
      2*(q*q)*(E.extSites.image (fun s=>(rawGroup s,receiving s))).card + E.visits := by
  apply le_trans _ (Nat.add_le_add_left (wins_price E) _)
  apply SplayLossRuns.group_sites E.extSites (rawWins E) rawGroup (fun s=>s.donor.val)
    RawLoss.name receiving _ (external_order E nonempty) _ _ q pos
  · exact fun i im j jm g nm=>congrArg receiving (equal_name im jm g nm)
  · intro i im j jm g row col
    exact return_unique im jm (Fin.ext row) col (congrArg (fun v:Nat×Nat×Bool=>v.2.2) g)
  · intro i im j jm k km v vm gI gK gV rI rK _ early left right
    have dI:=issuing_daughter (external_of_mem im)
    have dK:=issuing_daughter (external_of_mem km)
    have oi:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gI
    have ok:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gK
    have ov:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) gV
    change outgoing i=outgoing j at oi
    change outgoing k=outgoing j at ok
    change outgoing v=outgoing j at ov
    have jC:=oi ▸ dI.1
    let e : Fin E.dates:=⟨(layout E.skeleton).cut (outgoing j),(trees E.skeleton).entry jC⟩
    have vint:v.donor<e:=by
      change v.donor.val < (layout E.skeleton).cut (outgoing j)
      rw [←ov];exact (crossing_entry (external_of_mem vm)).1
    obtain ⟨T,U,amb,part,memb⟩:=(trees E.skeleton).piece ((trees E.skeleton).owner_mem j.donor)
    have sameI : i.donor=j.donor:=Fin.ext rI
    have sameK : k.donor=j.donor:=Fin.ext rK
    have jI:=sameI ▸ i.next.first
    have jK:=sameK ▸ k.next.first
    have jMem:=(memb j.donor).1 rfl
    have iD:=oi ▸ dI.2.2.1
    have kD:=ok ▸ dK.2.2.1
    obtain ⟨g,lo,hi,_,win⟩:=E.bracket_in_piece amb part (entry:=e) jMem jMem
      (k:=v.donor) (by simpa using early) vint jI jK v.next.first
      ((E.project_cell nonempty e _ i.global).2 ((trees E.skeleton).ambient jC iD))
      ((E.project_cell nonempty e _ k.global).2 ((trees E.skeleton).ambient jC kD)) left right
    have gj:g=j.donor:=le_antisymm (by simpa using hi) (by simpa using lo)
    subst g
    apply mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 j.donor.isLt,vm⟩,?_⟩
    exact ⟨j.donor,rfl,(congrArg (fun z:Nat×Nat×Bool=>z.1) gV).symm,win.1⟩

end
end SplayLaminar.Mixed.PartialExecution.RawLoss
#print axioms SplayLaminar.Mixed.PartialExecution.RawLoss.external_estimate
