import SplayLaminar.PacketSingletonSites

namespace SplayLaminar.Packet.Sweep
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n hi : Nat}

/-- The fixed names outside the selected set can touch on a near row only
if they belong to an initially external packet. This census counts any
number of true unpaired physical contacts in that packet just once. -/
theorem unselected_single_colors {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (H:Sweep n hi) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i → w i≤hi → ∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (Z:Finset Nat) :
    (∑i,(((H.step i).selectedSingles ((H.state 0).inorder.toFinset\H.selected f)).image (H.fineOrigin f Z)).card) ≤
      3*(∑i,(H.step i).paidOwn)+2*(2*(palette (H.state 0) f).card+Z.card+2)+H.nearFees T w := by
  let A:=(H.state 0).inorder.toFinset\H.selected f
  let Y:=externalNames (H.state 0) f\H.selected f
  let label:=H.fineOrigin f Z
  let ret:=fun i:Fin n=>(Y.filter (H.step i).retiringSingle).image label
  have ex:Y⊆externalNames (H.state 0) f:=Finset.sdiff_subset
  have support:(Y.image label).card≤2*(palette (H.state 0) f).card+Z.card+2:=
    protected_packets H.init mono ex Z
  have retWitness (e:Fin n×Pkt) (em:e∈datedSet ret) :
      ∃y,y∈Y ∧ y∉H.selected f ∧ e.2=label y ∧ (H.step e.1).retiringSingle y := by
    obtain ⟨y,ym,eq⟩:=Finset.mem_image.1 ((dated_mem ret e).1 em)
    obtain ⟨inY,paid⟩:=Finset.mem_filter.1 ym
    exact ⟨y,inY,(Finset.mem_sdiff.1 inY).2,eq.symm,paid⟩
  let key:=fun e=>if yes:e∈datedSet ret then Classical.choose (retWitness e yes) else 0
  have price:=H.first_release_sites f mono Z (H.selected f) Y ex (datedSet ret) key
    (fun e em=>by simpa [key,em,label] using Classical.choose_spec (retWitness e em))
    (fun i _ ym=>by by_contra no;exact H.unselected_reset no i ym)
    (fun i m found y p cap diff=>H.cross_selected ((H.step i).cross_target f found cap diff))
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
      (((H.step i).selectedSingles A).image label).card ≤
      2*(H.step i).paidOwn+(((H.step i).lowExterior Y).image label).card+(ret i).card := by
    let r:=H.step i
    have all:r.selectedSingles A⊆r.selectedSingles Y := by
      intro y mem
      have yA:=r.single_mem mem
      have yo: y∉H.selected f:=(mem_sdiff.1 yA).2
      have root:=r.single_root mem
      have yY:y∈Y:=mem_sdiff.2 ⟨H.root_external mono one yo root,yo⟩
      exact r.single_restrict mem yY
    have subset:(r.selectedSingles A).image label ⊆
        ((r.tips.image label) ∪ ((r.lowExterior Y).image label))∪ret i := by
      intro z zm
      obtain ⟨y,ym,rfl⟩:=mem_image.1 zm
      have inY:=all ym
      rcases r.singleton_class Y inY with tip|low|paid
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem label tip))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem label low))
      · exact mem_union_right _ (mem_image_of_mem label (mem_filter.2 ⟨r.single_mem inY,paid⟩))
    have cnt:=Finset.card_le_card subset
    have c1:=Finset.card_union_le ((r.tips.image label)∪((r.lowExterior Y).image label)) (ret i)
    have c2:=Finset.card_union_le (r.tips.image label) ((r.lowExterior Y).image label)
    have t:=r.tips_bound
    have ti:(r.tips.image label).card≤r.tips.card:=Finset.card_image_le
    change (((r.selectedSingles A).image label).card)≤2*r.paidOwn+((r.lowExterior Y).image label).card+(ret i).card
    omega
  have total:=Finset.sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total
  change (∑i,(((H.step i).selectedSingles A).image label).card)≤_
  omega

end
end SplayLaminar.Packet.Sweep
#print axioms SplayLaminar.Packet.Sweep.unselected_single_colors
