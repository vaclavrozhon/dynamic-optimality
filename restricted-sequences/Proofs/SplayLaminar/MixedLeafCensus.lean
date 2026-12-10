import SplayLaminar.RetainedPreferred
import SplayLaminar.MixedCenterIncidence
import SplayLaminar.MixedCenterLeaves

/-! Distinct leaf windows pay the whole native retained piece. The fixed
upper bound on the number of leaves also bounds physical row repetition. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained BinaryTree SplayTree SplayOrdinary
open SplayTraversal.Physical SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:SplayLaminar.Mixed.Execution)

def leafDates (A:Tree) : Finset (Fin H.dates) := univ.filter (fun i=>H.word i∈Center.tips A)

theorem leaf_count {A:Tree} (bst:A.IsBST) :
    (H.leafDates A).card≤(forksOf A).card+1 := by
  have sub:(H.leafDates A).image H.word⊆(Center.tips A).toFinset := by
    intro k km
    obtain ⟨i,im,rfl⟩:=mem_image.1 km
    exact List.mem_toFinset.2 (mem_filter.1 im).2
  calc
    (H.leafDates A).card=((H.leafDates A).image H.word).card := (card_image_of_injective _ H.word_injective).symm
    _≤_ := card_le_card sub
    _≤_ := List.toFinset_card_le _
    _≤_ := Center.tips_budget bst

private theorem many_windows {ι σ:Type} [DecidableEq ι] [DecidableEq σ]
    (A:Finset ι) (D:Finset σ) (W:σ→Finset ι) (f:ι→Nat)
    (cover:∀i∈A,∃t∈D,i∈W t) :
    ∑i∈A,f i ≤ ∑t∈D,∑i∈W t,f i := by
  calc
    _≤∑i∈A,∑t∈D,if i∈W t then f i else 0:=by
      apply sum_le_sum
      intro i im
      obtain ⟨t,tm,iw⟩:=cover i im
      have s:=single_le_sum (s:=D) (f:=fun t=>if i∈W t then f i else 0) (fun _ _=>Nat.zero_le _) tm
      simpa only [iw,ite_true] using s
    _=∑t∈D,∑i∈A,if i∈W t then f i else 0:=sum_comm
    _≤_:=sum_le_sum (fun t _=>by
      rw [←sum_filter]
      exact sum_le_sum_of_subset (fun _ m=>(mem_filter.1 m).2))

theorem all_leaf_bill {Q A:Tree} (sub:WholeSubtree Q H.input) (top:Top A Q) (h:Nat) :
    2^h*(∑i∈H.pieceRows A,(H.freshColors A i).card) ≤
      ((forksOf A).card+1)*
        (2^h*(2*(Retained.keys A).card+1) + 2*Center.pay h (2*(Retained.keys A).card+1)
          (H.pieceRows A).card (∑i∈H.pieceRows A,H.rcRow i) (∑i∈H.pieceRows A,H.physicalVolume i)) := by
  obtain ⟨a,b,_,window⟩:=H.subtree_window sub
  let W:=fun t:Fin H.dates=>insert t (H.centerRows (H.word t) a t)
  let f:=fun i:Fin H.dates=>(H.freshColors A i).card
  have cov:∀i∈H.pieceRows A,∃t∈H.leafDates A,i∈W t:=by
    intro i im
    have ia:= (mem_filter.1 im).2
    have iq:=top.retains ia
    have qr:=(same_requests _ _).mem_iff.mp ((H.subtree_row_mem sub i).mpr iq)
    obtain ⟨c,cl,cq⟩:=Center.tip_below top (subtree_bst H.inputBST sub) qr ia
    have ca:=Center.tip_mem cl
    obtain ⟨k,kt,ck⟩:=H.query_date (sub.key_mem (top.retains ca))
    let t:Fin H.dates:=⟨k,kt⟩
    have wt:H.word t=c:=ck
    refine ⟨t,mem_filter.2 ⟨mem_univ _,wt ▸ cl⟩,?_⟩
    rcases lt_trichotomy i t with earlier|same|later
    · apply mem_insert_of_mem
      have iw:=(during_mem.1 ((window i).2 iq)).1
      exact mem_filter.2 ⟨during_mem.2 ⟨iw,earlier⟩,wt ▸ H.subtree_in_component i cq⟩
    · exact same ▸ mem_insert_self ..
    · apply ((H.after later i.isLt).1 ?_).elim
      change H.word t∈(H.row i.val).tree
      rwa [wt]
  have per (t:Fin H.dates) (tm:t∈H.leafDates A) :
      2^h*(∑i∈W t,f i)≤2^h*(2*(Retained.keys A).card+1)+
        2*Center.pay h (2*(Retained.keys A).card+1) (H.pieceRows A).card
          (∑i∈H.pieceRows A,H.rcRow i) (∑i∈H.pieceRows A,H.physicalVolume i) := by
    have notSelf:t∉H.centerRows (H.word t) a t := by
      intro bad
      have n: t.val<t.val:=(during_mem.mp (mem_filter.1 bad).1).2
      omega
    change 2^h*(∑i∈insert t _,f i)≤_
    rw [sum_insert notSelf,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (H.freshColor_bound _ _))
      (H.center_bill sub top window t (Center.tip_mem (mem_filter.1 tm).2) h)
  have groups:=H.leaf_count (top.ordered (subtree_bst H.inputBST sub))
  calc
    _ ≤ 2^h*(∑t∈H.leafDates A,∑i∈W t,f i):=Nat.mul_le_mul_left _ (many_windows _ _ _ _ cov)
    _ = ∑t∈H.leafDates A,2^h*(∑i∈W t,f i):=mul_sum ..
    _ ≤ ∑_∈H.leafDates A,_ :=sum_le_sum per
    _ ≤ _:=by simp only [sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ groups

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.all_leaf_bill
