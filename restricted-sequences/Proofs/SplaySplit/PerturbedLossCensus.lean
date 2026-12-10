import SplaySplit.PerturbedResidents

namespace SplaySplit.Perturbed.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet SplayLaminar.Packet.Retirement
noncomputable section

namespace Sweep
variable {n hi : Nat} (H:Sweep n hi)

theorem root_external {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f) {y i}
    (outside:y∉H.selected f) (hit:y∈(H.step i).roots) :
    y∈externalNames (H.state 0) f := by
  have pre:=H.active_pre mono one outside hit le_rfl
  have free:=((H.step i).active_data (H.ordered _) f hit (H.unselected_source outside _)).2
  have release:=pre.symm.trans free
  have old:=((H.inventory _ _).1 (H.active_live outside hit le_rfl)).1
  refine mem_filter.2 ⟨List.mem_toFinset.2 old,?_⟩
  cases own:smaller y none (H.state 0) with
  | none=>simp [origin,own,boundCode]
  | some a=>
    have lt:=smaller_lt (H.state 0) none (by simp) a own
    have weak:=mono lt.le
    have diff:f a≠f y:=by intro eq;simp [starts,current,own,tag,eq,Tag.drop] at release
    simp [origin,own,boundCode]
    omega

abbrev Pkt := (Nat×Nat)×Nat

def lossRows (f:Nat→Nat) (Z:Finset Nat) : Finset (Fin n×Pkt) := by
  classical
  exact univ.biUnion (fun i=>(((H.step i).roots\H.selected f).filter (H.step i).Loses).image
    (fun y=>(i,H.fineOrigin f Z y)))

theorem mem_lossRows {f:Nat→Nat} {Z:Finset Nat} (e:Fin n×Pkt) :
    e∈H.lossRows f Z ↔ ∃y,y∉H.selected f ∧ (H.step e.1).Loses y ∧ H.fineOrigin f Z y=e.2 := by
  classical
  constructor
  · intro mem
    obtain ⟨i,_,inside⟩:=mem_biUnion.1 mem
    obtain ⟨y,yin,rfl⟩:=mem_image.1 inside
    obtain ⟨ys,loss⟩:=mem_filter.1 yin
    exact ⟨y,(mem_sdiff.1 ys).2,loss,rfl⟩
  · rintro ⟨y,out,loss,label⟩
    apply mem_biUnion.2 ⟨e.1,mem_univ _,?_⟩
    exact mem_image.2 ⟨y,mem_filter.2 ⟨mem_sdiff.2
      ⟨(H.step e.1).loss_active (H.ordered _) loss,out⟩,loss⟩,Prod.ext rfl label⟩

theorem loss_census {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f) (Z:Finset Nat) (k:Nat) :
    2*k*(H.lossRows f Z).card ≤ (2*(palette (H.state 0) f).card+Z.card+2)*k^2+
      4*∑i:Fin n,(H.step i).roots.card := by
  classical
  let events:=H.lossRows f Z
  by_cases empty:events=∅
  · change 2*k*events.card≤_;simp [empty]
  obtain ⟨seed,_⟩:=nonempty_iff_ne_empty.2 empty
  let key:=fun e:Fin n×Pkt=>if h:e∈events then Classical.choose ((H.mem_lossRows e).1 h) else 0
  have data (e:Fin n×Pkt) (em:e∈events) : key e∉H.selected f ∧ (H.step e.1).Loses (key e) ∧
      H.fineOrigin f Z (key e)=e.2 := by
    simpa [key,em] using Classical.choose_spec ((H.mem_lossRows e).1 em)
  have visited (e:Fin n×Pkt) (em:e∈events) := (H.step e.1).loss_active (H.ordered _) (data e em).2.1
  have unique:Set.InjOn key events:=by
    intro e em d dm eq
    have order (a b:Fin n×Pkt) (am:a∈events) (bm:b∈events) (same:key a=key b) : ¬a.1<b.1 := by
      intro earlier
      exact H.no_later_after_loss mono one (data a am).1 (data a am).2.1 earlier (same ▸ visited b bm)
    apply Prod.ext
    · exact le_antisymm (le_of_not_gt (order d e dm em eq.symm)) (le_of_not_gt (order e d em dm eq))
    · exact (data e em).2.2.symm.trans ((congrArg (H.fineOrigin f Z) eq).trans (data d dm).2.2)
  let Y:=events.image key
  let pick:=fun y:Nat=>if h:y∈Y then Classical.choose (mem_image.1 h) else seed
  have choice (y) (ym:y∈Y) : pick y∈events ∧ key (pick y)=y := by
    simpa [pick,ym] using Classical.choose_spec (mem_image.1 ym)
  let date:=fun y=>(pick y).1
  let p:=H.fineOrigin f Z
  have picked (y) (ym:y∈Y) : y∉H.selected f ∧ (H.step (date y)).Loses y ∧ p y=(pick y).2 := by
    have h:=data (pick y) (choice y ym).1
    rwa [(choice y ym).2] at h
  have active (y) (ym:y∈Y): y∈(H.step (date y)).roots:=(H.step _).loss_active (H.ordered _) (picked y ym).2.1
  have sub:Y⊆externalNames (H.state 0) f := fun y ym=>H.root_external mono one (picked y ym).1 (active y ym)
  have blocks:=protected_packets H.init mono sub Z
  change (Y.image p).card≤_ at blocks
  let count:=fun b=>(Y.filter (fun y=>p y=b)).card
  have square: (∑b∈Y.image p,(count b)^2)≤4*∑i:Fin n,(H.step i).roots.card := by
    apply ordered_exposure_squares Y p date (fun i=>(H.step i).roots) univ (by simp)
    · intro x xm y ym same early
      exact H.same_packet_wait mono one (picked x xm).1 (picked y ym).1 (active x xm) (active y ym)
        (congrArg Prod.fst same) early
    · intro w wm t tm
      have width: (Y.filter (fun y=>p y=w ∧ date y=t)).card≤1 := by
        apply card_le_one.2
        intro x xm y ym
        obtain ⟨xx,xp,xd⟩:=mem_filter.1 xm
        obtain ⟨yy,yp,yd⟩:=mem_filter.1 ym
        have eq:pick x=pick y:=Prod.ext (xd.trans yd.symm)
            ((picked x xx).2.2.symm.trans ((xp.trans yp.symm).trans (picked y yy).2.2))
        exact (choice x xx).2.symm.trans ((congrArg key eq).trans (choice y yy).2)
      omega
  have young (b:Pkt):2*k*count b≤k^2+(count b)^2:=by
    rcases le_total k (count b) with small|big
    · obtain ⟨d,ed⟩:=Nat.exists_eq_add_of_le small;rw [ed];nlinarith
    · obtain ⟨d,ed⟩:=Nat.exists_eq_add_of_le big;rw [ed];nlinarith
  have total:=sum_le_sum (s:=Y.image p) fun b _=>young b
  have bins:(∑b∈Y.image p,count b)=Y.card:=by
    change (∑b∈Y.image p,(Y.filter (fun y=>p y=b)).card)=_
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.2 (fun y ym=>mem_image_of_mem p ym)]
  have bij:Y.card=events.card:=Finset.card_image_of_injOn unique
  rw [←mul_sum,bins,bij,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at total
  exact total.trans (Nat.add_le_add (Nat.mul_le_mul_right _ blocks) square)

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.loss_census
