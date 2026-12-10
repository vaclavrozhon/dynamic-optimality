import SplayLaminar.PacketSingletonCensus
import SplayLaminar.PacketPendingHull

/-! Singletons may be billed before their first different-color match, even
when their key takes part in such a match later in the same sweep. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset Retirement
open SplayTraversal.Physical SplayTraversal.Physical.GapHolder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

theorem initial_release_by_date (f : Nat→Nat) (mono:Monotone f) (Z Y : Finset Nat)
    (external : Y⊆externalNames (H.state 0) f)
    (sites : Finset (Fin n×(Nat×Nat)×Nat)) (key : Fin n×(Nat×Nat)×Nat→Nat)
    (site : ∀e∈sites,key e∈Y ∧ e.2=H.fineOrigin f Z (key e) ∧ (H.step e.1).retiringSingle (key e))
    (quiet : ∀e∈sites,∀i : Fin n,i<e.1→key e∉(H.step i).resetsAt f)
    (fresh : ∀e∈sites,∀i : Fin n,i<e.1→¬(H.step i).Cross f (key e))
    (sep : ∀i x,(H.step i).source=some x→∀p∈(H.state 0).inorder,∀y∈(H.state 0).inorder,p<x→x<y→f p≠f y) :
    sites.card≤(univ.filter (fun i=>(H.step i).source≠none)).card+2*(palette (H.state 0) f).card+Z.card+2 := by
  let days:=univ.filter (fun i=>(H.step i).source≠none)
  let keys:=(H.state 0).inorder.toFinset
  let packets:=Y.image (H.fineOrigin f Z)
  let w:=fun i=>(H.step i).pivot
  let T:=fun i=>(H.step i).originalTree
  have data (i : Fin n) (di:i∈days):=(H.step i).own_origin_data (mem_filter.1 di).2
  have bill:=initial_packet_singles sites keys days packets f (H.fineOrigin f Z)
    (fun a=>a.1.1-1) key T w H.cut H.floor_mono
    (fun i di=>(data i di).1) (fun i di=>(data i di).2.1) (fun i di=>(data i di).2.2.2.2.2.1)
    (fun i di p pm y ym _ px xy=>sep i _ (data i di).2.2.1 _ (List.mem_toFinset.1 pm) _ (List.mem_toFinset.1 ym) px xy)
    (by
      intro e em
      obtain ⟨inY,label,mark⟩:=site e em
      obtain ⟨own,xy,_,_,mat⟩:=(H.step e.1).retiring_data mark
      exact ⟨mem_filter.2 ⟨mem_univ _,own⟩,mem_image.2 ⟨_,inY,label.symm⟩,label.symm,xy,mat⟩)
    (by
      intro e em p ed lp px
      obtain ⟨_,label,mark⟩:=site e em
      obtain ⟨own,xy,yh,inT,_⟩:=(H.step e.1).retiring_data mark
      obtain ⟨bst,has,src,lx,xh,_,shape⟩:=(H.step e.1).own_origin_data own
      have yclip:key e∈(clip (H.cut e.1.castSucc) hi (T e.1)).inorder:=by
        rw [clip_filter _ bst]
        exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 inT,decide_eq_true ⟨lx.trans xy.le,yh⟩⟩
      have lower:=clip_preserves_interior bst (lx.trans xy.le) yh lp (px.le.trans xh) ed
      have localE:(key e,some p)∈holders none (H.state e.1.castSucc):=by
        rw [shape,←lower]
        exact stored (clip_order _ _ _ bst) none yclip
      obtain ⟨ym,impossible|⟨a,am,pid⟩⟩:=holder_origin _ _ _ _ localE
      · contradiction
      · have pa: p=a:=Option.some.inj pid
        have p0:=((H.inventory _ _).1 (pa ▸ am)).1
        have y0:=((H.inventory _ _).1 ym).1
        have foreign:=sep e.1 _ src p p0 _ y0 px xy
        have initial:=H.origin_before f e.1.castSucc foreign
          (fun i it=>quiet e em i it)
          (fun i it m hm cap=>fresh e em i it ((H.step i).cross_target f hm cap foreign))
          localE 0 (Fin.zero_le _)
        have old:smaller (key e) none (H.state 0)=some p:=(holder_named H.init initial).2.symm
        refine ⟨List.mem_toFinset.2 p0,?_⟩
        rw [label]
        simp [fineOrigin,origin,old,boundCode])
  have small:packets.card≤2*(palette (H.state 0) f).card+Z.card+2:=
    protected_packets H.init mono external Z
  change sites.card≤days.card+2*(palette (H.state 0) f).card+Z.card+2
  omega


/-- An arbitrary time-varying set of still-uncrossed, initially external
names. Their union may eventually include any number of future crossers.
Only their history through the date of the true singleton is relevant. -/
theorem pending_single_colors {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (Z:Finset Nat)
    (names : Fin n → Finset Nat) (ext : ∀i,names i⊆externalNames (H.state 0) f)
    (quiet : ∀i,∀y∈names i,∀t < i,y∉(H.step t).resetsAt f)
    (fresh : ∀i,∀y∈names i,∀t < i,¬(H.step t).Cross f y) :
    (∑i,(((H.step i).selectedSingles (names i)).image (H.fineOrigin f Z)).card) ≤
      3*(∑i,(H.step i).paidOwn)+2*(2*(palette (H.state 0) f).card+Z.card+2)+H.nearFees T w := by
  let Y:=externalNames (H.state 0) f
  let label:=H.fineOrigin f Z
  let ret:=fun i:Fin n=>((names i).filter (H.step i).retiringSingle).image label
  have ex:Y⊆externalNames (H.state 0) f:=Finset.Subset.refl _
  have support:(Y.image label).card≤2*(palette (H.state 0) f).card+Z.card+2:=
    protected_packets H.init mono ex Z
  have witness (e:Fin n×Pkt) (em:e∈datedSet ret) :
      ∃y,y∈names e.1 ∧ e.2=label y ∧ (H.step e.1).retiringSingle y := by
    obtain ⟨y,ym,eq⟩:=Finset.mem_image.1 ((dated_mem ret e).1 em)
    obtain ⟨inName,paid⟩:=Finset.mem_filter.1 ym
    exact ⟨y,inName,eq.symm,paid⟩
  let key:=fun e=>if yes:e∈datedSet ret then Classical.choose (witness e yes) else 0
  have chosen (e) (inE:e∈datedSet ret) :
      key e∈names e.1 ∧ e.2=label (key e) ∧ (H.step e.1).retiringSingle (key e) := by
    simpa [key,inE] using Classical.choose_spec (witness e inE)
  have price:=H.initial_release_by_date f mono Z Y ex (datedSet ret) key
    (fun e em=>⟨ext _ (chosen e em).1,(chosen e em).2⟩)
    (fun e em=>quiet _ _ (chosen e em).1) (fun e em=>fresh _ _ (chosen e em).1)
    (by
      intro i x src p pm y _ px xy eq
      have low:=mono px.le
      have high:=mono xy.le
      have impossible:=one i x src p pm (by omega)
      omega)
  rw [dated_card] at price
  have days:(univ.filter (fun i=>(H.step i).source≠none)).card=∑i,(H.step i).paidOwn := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases src:(H.step i).source=none <;> simp [src,SweepRow.own_eq]
  rw [days] at price
  have outside:=H.own_exterior_fees P cuts real active Y label
  have row (i:Fin n) :
      (((H.step i).selectedSingles (names i)).image label).card ≤
      2*(H.step i).paidOwn+(((H.step i).lowExterior Y).image label).card+(ret i).card := by
    let r:=H.step i
    have subset:(r.selectedSingles (names i)).image label ⊆
        ((r.tips.image label) ∪ ((r.lowExterior Y).image label))∪ret i := by
      intro z zm
      obtain ⟨y,ym,rfl⟩:=mem_image.1 zm
      have name:=r.single_mem ym
      have inY:=r.single_restrict ym (ext i name)
      rcases r.singleton_class Y inY with tip|low|paid
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem label tip))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem label low))
      · exact mem_union_right _ (mem_image_of_mem label (mem_filter.2 ⟨name,paid⟩))
    have cnt:=Finset.card_le_card subset
    have c1:=Finset.card_union_le ((r.tips.image label)∪((r.lowExterior Y).image label)) (ret i)
    have c2:=Finset.card_union_le (r.tips.image label) ((r.lowExterior Y).image label)
    have t:=r.tips_bound
    have ti:(r.tips.image label).card≤r.tips.card:=Finset.card_image_le
    change (((r.selectedSingles (names i)).image label).card)≤2*r.paidOwn+((r.lowExterior Y).image label).card+(ret i).card
    omega
  have total:=Finset.sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total
  change (∑i,(((H.step i).selectedSingles (names i)).image label).card)≤_
  omega

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.initial_release_by_date
#print axioms SplayLaminar.Packet.Sweep.pending_single_colors
