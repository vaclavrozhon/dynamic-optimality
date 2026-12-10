import SplayLaminar.MixedCenterGeometry
import SplayLaminar.MixedCenterPrice

/-! Single-center accounting in the genuine mixed ordinary Splay word. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained BinaryTree SplayTree SplayOrdinary
open SplayTraversal.Physical SplayTraversal.Fringe DequeSplay.StaticPath Finset
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H : SplayLaminar.Mixed.Execution)

def pieceRows (A:Tree) : Finset (Fin H.dates) := univ.filter (fun i=>H.word i∈A)
def freshColors (A:Tree) (i:Fin H.dates) := (H.freshNames i.val).image (color (Retained.keys A))
def rcRow (i:Fin H.dates) := (Gap.receiverSet H.initial H.word i).card
def physicalVolume (i:Fin H.dates) := (visited (splaySeq H.initial H.word i.castSucc) (H.word i)).length

theorem original_has (i:Fin H.dates) : H.word i∈H.initial :=
  (H.same _).2 (request_in (H.row_mem i.isLt))

theorem freshColor_bound (A:Tree) (i:Fin H.dates) : (H.freshColors A i).card≤2*(Retained.keys A).card+1 := by
  apply (card_le_card (t:=range (2*(Retained.keys A).card+1)) ?_).trans_eq (card_range _)
  intro j m
  obtain ⟨x,_,rfl⟩:=mem_image.1 m
  exact mem_range.2 (color_live _ _)

def centerRows (c : Nat) (a:Fin (H.dates+1)) (t:Fin H.dates) :=
  (during a t.castSucc).filter (fun i=>InComponent H.word i c)

private theorem colors_split {M:Nat} (cap:∀y∈H.initial,y≤M) {t i:Fin H.dates}
    (it:i<t) (inside:InComponent H.word i (H.word t)) (A:Tree) :
    H.freshColors A i ⊆ colors (color (Retained.keys A)) (rowHits H.initial H.word i
        (Center.lo H.word (H.word t) i.castSucc) (H.word t)) ∪
      colors (color (Retained.keys A)) (rowHits H.initial H.word i (H.word t)
        (Center.hi H.word M (H.word t) i.castSucc)) := by
  have wb:=Center.bounds_word H.original_has cap
  have pend:=Center.pending_of H.word_injective it
  have self:=(Center.inside_iff H.word wb (wb t) H.word_injective pend).mpr inside
  intro z m
  obtain ⟨y,ym,rfl⟩:=mem_image.1 m
  obtain ⟨visit,tree⟩:=(H.mem_fresh i.isLt).1 ym
  have yc:=H.subtree_in_component i tree
  have physical:y∈visited (splaySeq H.initial H.word i.castSucc) (H.word i) := by
    rw [←H.state_agrees i];exact visit
  have yM:=cap y ((H.same _).2 (H.on_input i.isLt visit))
  obtain ⟨yl,yr⟩:=(Center.same_gap H.word wb (wb t) yM H.word_injective pend yc).mp self
  by_cases left:y≤H.word t
  · exact mem_union_left _ (mem_image.2 ⟨y,List.mem_toFinset.2 (Center.hit_parts.mpr ⟨physical,yl,left⟩),rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨y,List.mem_toFinset.2 (Center.hit_parts.mpr ⟨physical,le_of_not_ge left,yr⟩),rfl⟩)

theorem center_bill {Q A:Tree} (sub:WholeSubtree Q H.input) (top:Top A Q)
    {a b:Fin (H.dates+1)} (window:∀i:Fin H.dates,i∈during a b ↔ H.word i∈Q)
    (t:Fin H.dates) (tc:H.word t∈A) (h:Nat) :
    2^h*(∑i∈H.centerRows (H.word t) a t,(H.freshColors A i).card) ≤
       2*Center.pay h (2*(Retained.keys A).card+1) (H.pieceRows A).card
          (∑i∈H.pieceRows A,H.rcRow i) (∑i∈H.pieceRows A,H.physicalVolume i) := by
  let M:=(Retained.keys H.initial).sup id
  have cap:∀y∈H.initial,y≤M := fun _ ym=>Finset.le_sup (f:=id) (keys_mem.2 ym)
  have tw:=(window t).mpr (top.retains tc)
  have at_:a≤t.castSucc:=(during_mem.mp tw).1
  have topBST:=subtree_bst H.inputBST sub
  have contained (i:Fin H.dates) (im:i∈during a t.castSucc) (yes:InComponent H.word i (H.word t)) :
      i∈H.pieceRows A := by
    have iw:i∈during a b:=during_mem.mpr ⟨(during_mem.mp im).1,lt_trans (during_mem.mp im).2 (during_mem.mp tw).2⟩
    have q0:=(H.subtree_row_mem sub i).mpr ((window i).mp iw)
    exact mem_filter.2 ⟨mem_univ _,top.closed topBST _ ((same_requests _ _).mem_iff.mp q0) _
      tc (H.antichain_source (during_mem.mp im).2 yes)⟩
  have native:=Center.two_arms H.branch_fresh_hits H.initialBST H.original_has cap H.word_injective
    t a at_ (H.pieceRows A) contained (color (Retained.keys A)) (color_mono _) (2*(Retained.keys A).card+1)
    (fun _=>color_live _ _) (fun i im y eq=>(own_color (x:=H.word i) (y:=y) (keys_mem.2 (mem_filter.1 im).2)).mp eq.symm |>.symm) h
  apply le_trans _ native
  apply Nat.mul_le_mul_left
  rw [←sum_add_distrib]
  have subrow:H.centerRows (H.word t) a t⊆during a t.castSucc:=filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset subrow)
  apply sum_le_sum
  intro i im
  have ⟨inW,yes⟩:=mem_filter.1 im
  exact (card_le_card (H.colors_split cap (during_mem.mp inW).2 yes A)).trans (card_union_le _ _)

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.center_bill
