import SplayLaminar.MixedCenteredPrice
import SplayLaminar.MixedCenterIncidence
import SplayLaminar.MixedPartialExecution
import SplayLaminar.MixedSparseFuture

/-! Both arms of a pending retained leaf price physical hits in the entire
closed rank hull of the current input subtree. -/
namespace SplayLaminar.Mixed.PartialExecution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained BinaryTree SplayTree SplayOrdinary
open SplayTraversal.Physical SplayTraversal.Fringe DequeSplay.StaticPath SplayLaminar.Packet Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:SplayLaminar.Mixed.PartialExecution)

def coreColors (A:Tree) (i:Fin E.dates) := (E.names i).image (color (Retained.keys A))

theorem centered {M:Nat} (cap:∀y∈E.initial,y≤M) : Center.CenteredHits E.initial E.word M := by
  intro t i it y measured
  obtain ⟨hit,low,high⟩:=Center.hit_parts.mp measured
  have capY:=cap y (mem_iff_mem_toKeyList.2 ((seq_keys E.initial E.word i.castSucc) ▸
    mem_iff_mem_toKeyList.1 (visited_mem hit)))
  have wb:=Center.bounds_word E.present cap
  have before: E.word t∈(E.skeleton.row i.val).tree :=
    E.skeleton.hit_future_prefix E.initial E.initialBST E.contains it
     ((E.skeleton.ambient_hits E.initial i) ▸ hit) ⟨fun j ji=> (Center.lo_le_iff E.word).mp low j ji,
       fun j ji=>(Center.hi_ge_iff E.word wb (wb t) capY).mp high j ji⟩
  have ic:=E.skeleton.subtree_in_component i before
  have pend:=Center.pending_of E.skeleton.word_injective it
  have loc:=(Center.inside_iff E.word wb (wb t) E.skeleton.word_injective pend).mpr ic
  have lc:=(Center.lo_le_iff E.word).1 loc.1
  have hc:=(Center.hi_ge_iff E.word wb (wb t) (wb i)).1 loc.2
  refine ⟨⟨?_,?_⟩,ic⟩
  · intro j ji below
    have ne:=pend j ji
    change E.word j≠E.word t at ne
    by_cases less:E.word j<E.word t
    · exact (Center.lo_le_iff E.word).1 low j ji less
    · have lit:=hc j ji (by omega)
      omega
  · intro j ji above
    have ne:=pend j ji
    change E.word j≠E.word t at ne
    by_cases less:E.word t<E.word j
    · exact (Center.hi_ge_iff E.word wb (wb t) capY).1 high j ji less
    · have lit:=lc j ji (by omega)
      omega

theorem coreColor_bound (A:Tree) (i:Fin E.dates) : (E.coreColors A i).card≤2*(Retained.keys A).card+1 := by
  apply (card_le_card (t:=range (2*(Retained.keys A).card+1)) ?_).trans_eq (card_range _)
  intro j m
  obtain ⟨x,_,rfl⟩:=mem_image.1 m
  exact mem_range.2 (color_live _ _)

private theorem colors_split {M:Nat} (cap:∀y∈E.initial,y≤M) {t i:Fin E.dates}
    (it:i<t) (inside:InComponent E.word i (E.word t)) (A:Tree) :
    E.coreColors A i ⊆ colors (color (Retained.keys A)) (rowHits E.initial E.word i
        (Center.lo E.word (E.word t) i.castSucc) (E.word t)) ∪
      colors (color (Retained.keys A)) (rowHits E.initial E.word i (E.word t)
        (Center.hi E.word M (E.word t) i.castSucc)) := by
  have wb:=Center.bounds_word E.present cap
  have pend:=Center.pending_of E.skeleton.word_injective it
  have self:=(Center.inside_iff E.word wb (wb t) E.skeleton.word_injective pend).mpr inside
  intro z m
  obtain ⟨y,ym,rfl⟩:=mem_image.1 m
  obtain ⟨phys,act⟩:=E.mem_names.mp ym
  have yc:=E.active_component act
  have yM:=cap y (mem_iff_mem_toKeyList.2 ((seq_keys E.initial E.word i.castSucc) ▸
    mem_iff_mem_toKeyList.1 (visited_mem phys)))
  obtain ⟨yl,yr⟩:=(Center.same_gap E.word wb (wb t) yM E.skeleton.word_injective pend yc).mp self
  by_cases left:y≤E.word t
  · exact mem_union_left _ (mem_image.2 ⟨y,List.mem_toFinset.2 (Center.hit_parts.mpr ⟨phys,yl,left⟩),rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨y,List.mem_toFinset.2 (Center.hit_parts.mpr ⟨phys,le_of_not_ge left,yr⟩),rfl⟩)

theorem center_bill {Q A:Tree} (sub:WholeSubtree Q E.skeleton.input) (top:Top A Q)
    {a b:Fin (E.skeleton.dates+1)} (window:∀i:Fin E.skeleton.dates,i∈during a b ↔ E.skeleton.word i∈Q)
    (t:Fin E.skeleton.dates) (tc:E.skeleton.word t∈A) (h:Nat) :
    2^h*(∑i∈E.skeleton.centerRows (E.skeleton.word t) a t,(E.coreColors A i).card) ≤
       2*Center.pay h (2*(Retained.keys A).card+1) (E.skeleton.pieceRows A).card
          (∑i∈E.skeleton.pieceRows A,(Gap.receiverSet E.initial E.word i).card) (∑i∈E.skeleton.pieceRows A,(E.truePath i).length) := by
  let M:=(Retained.keys E.initial).sup id
  have cap:∀y∈E.initial,y≤M := fun _ ym=>Finset.le_sup (f:=id) (keys_mem.2 ym)
  have tw:=(window t).mpr (top.retains tc)
  have at_:a≤t.castSucc:=(during_mem.mp tw).1
  have topBST:=subtree_bst E.skeleton.inputBST sub
  have contained (i:Fin E.skeleton.dates) (im:i∈during a t.castSucc) (yes:InComponent E.skeleton.word i (E.skeleton.word t)) :
      i∈E.skeleton.pieceRows A := by
    have iw:i∈during a b:=during_mem.mpr ⟨(during_mem.mp im).1,lt_trans (during_mem.mp im).2 (during_mem.mp tw).2⟩
    have q0:=(E.skeleton.subtree_row_mem sub i).mpr ((window i).mp iw)
    exact mem_filter.2 ⟨mem_univ _,top.closed topBST _ ((same_requests _ _).mem_iff.mp q0) _
      tc (E.skeleton.antichain_source (during_mem.mp im).2 yes)⟩
  have native:=Center.centered_arms (E.centered cap) E.initialBST E.present cap E.skeleton.word_injective
    t a at_ (E.skeleton.pieceRows A) contained (color (Retained.keys A)) (color_mono _) (2*(Retained.keys A).card+1)
    (fun _=>color_live _ _) (fun i im y eq=>(own_color (x:=E.skeleton.word i) (y:=y) (keys_mem.2 (mem_filter.1 im).2)).mp eq.symm |>.symm) h
  apply le_trans _ native
  apply Nat.mul_le_mul_left
  rw [←sum_add_distrib]
  have subrow:E.skeleton.centerRows (E.skeleton.word t) a t⊆during a t.castSucc:=filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset subrow)
  apply sum_le_sum
  intro i im
  have ⟨inW,yes⟩:=mem_filter.1 im
  exact (card_le_card (E.colors_split cap (during_mem.mp inW).2 yes A)).trans (card_union_le _ _)

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.center_bill
