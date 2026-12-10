import SplayLaminar.PacketLossStep
import SplayLaminar.PacketSpacedDates

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

theorem loss_log {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (Z:Finset Nat)
    (cover : ∀y∈(H.state 0).inorder,y∈H.selected f → y∈Z) (K:Nat) :
    (K+1)*(H.lossRows f Z).card ≤
      (K+1)*((2*(palette (H.state 0) f).card+Z.card+2)*(5+3*(K.log2+1))+
        3*∑i,(H.step i).paidOwn+H.nearFees T w)+∑i,(H.step i).roots.card := by
  let E:=H.lossRows f Z
  let D:=fun p:Pkt=>(E.filter (fun e=>e.2=p)).image Prod.fst
  have day (i:Fin n) (p:Pkt): i∈D p ↔ (i,p)∈E := by
    constructor
    · intro m
      obtain ⟨⟨j,q⟩,e,eq⟩:=mem_image.1 m
      obtain ⟨original,pq⟩:=mem_filter.1 e
      simpa only [←eq,←pq] using original
    · intro m
      exact mem_image.2 ⟨(i,p),mem_filter.2 ⟨m,rfl⟩,rfl⟩
  let labels:=E.image Prod.snd
  let A:=(H.state 0).inorder.toFinset \ H.selected f
  let singles:=fun i:Fin n=>((H.step i).selectedSingles A).image (H.fineOrigin f Z)
  let fee:=fun p:Pkt=>fun i:Fin n=>if p∈singles i then 1 else 0
  let c:=3+3*(K.log2+1)
  have bound (p:Pkt): (K+1)*(D p).card≤(K+1)*(c+∑i,fee p i)+∑i,(H.fineGround f Z i p).card := by
    apply spaced_dates_budget
    · intro i m
      obtain ⟨x,out,loss,xp⟩:=(H.mem_lossRows _).1 ((day i p).1 m)
      exact card_pos.2 ⟨x,mem_filter.2 ⟨mem_sdiff.2 ⟨(H.step i).loss_active (H.ordered _) loss,out⟩,xp⟩⟩
    · intro i l j _ ij
      have result:=H.loss_span_step mono one cover ((day i p).1 l) ij
      refine ⟨result.1,fun zero=>result.2 ?_⟩
      intro y inG sin
      obtain ⟨early,yp⟩:=mem_filter.1 inG
      obtain ⟨root,out⟩:=mem_sdiff.1 early
      have y0:=((H.inventory _ _).1 (H.active_live out root le_rfl)).1
      have sel:=SweepRow.unmatched_in sin (show y∈A from mem_sdiff.2 ⟨List.mem_toFinset.2 y0,out⟩)
      have yes : p∈singles i:=mem_image.2 ⟨y,sel,yp⟩
      simp [fee,yes] at zero
  have counts (p:Pkt) : (D p).card=(E.filter (fun e=>e.2=p)).card := by
    apply card_image_of_injOn
    intro ⟨i,a⟩ ma ⟨j,b⟩ mb eq
    exact Prod.ext eq ((mem_filter.1 ma).2.trans (mem_filter.1 mb).2.symm)
  have total : (∑p∈labels,(D p).card)=E.card := by
    simp only [counts]
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.2 (fun e em=>mem_image_of_mem Prod.snd em)]
  have actual (i:Fin n): (∑p∈labels,(H.fineGround f Z i p).card)≤(H.step i).roots.card := by
    simp only [fineGround,sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans (card_le_card sdiff_subset)
  have receipt (i:Fin n): (∑p∈labels,fee p i)≤(singles i).card := by
    have sub: (labels.filter (fun p=>p∈singles i)).card≤(singles i).card:=card_le_card (fun _ m=>(mem_filter.1 m).2)
    rw [Finset.card_eq_sum_ones,Finset.sum_filter] at sub
    exact sub
  have labelSub : labels ⊆ (externalNames (H.state 0) f).image (H.fineOrigin f Z) := by
    intro p pm
    obtain ⟨⟨i,q⟩,m,pq⟩:=mem_image.1 pm
    obtain ⟨y,yo,loss,label⟩:=(H.mem_lossRows _).1 m
    exact mem_image.2 ⟨y,H.root_external mono one yo ((H.step i).loss_active (H.ordered _) loss),label.trans pq⟩
  have labelBound:= (card_le_card labelSub).trans (protected_packets H.init mono (Finset.Subset.refl _) Z)
  have reserves:=H.unselected_single_colors P cuts real active f mono one Z
  have sumFees:=sum_le_sum (s:=univ) (fun i _=>receipt i)
  have sumVol:=sum_le_sum (s:=univ) (fun i _=>actual i)
  rw [sum_comm] at sumFees sumVol
  have bill:=sum_le_sum (s:=labels) (fun p _=>bound p)
  simp only [←mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,total] at bill
  have tall:=Nat.mul_le_mul_right c labelBound
  have cap:=Nat.add_le_add (Nat.mul_le_mul_left (K+1) (Nat.add_le_add tall (sumFees.trans reserves))) sumVol
  have full:=bill.trans cap
  dsimp only [c,E] at full
  nlinarith only [full]

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.loss_log
