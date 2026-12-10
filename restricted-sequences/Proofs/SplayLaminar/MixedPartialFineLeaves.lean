import SplayLaminar.MixedPartialFineWindow
import SplayLaminar.MixedLeafCensus

/-! Cover the sparse physical color incidences by the original query
tree's retained leaves. Dormant ranks need not themselves be queried. -/
namespace SplayLaminar.Mixed.PartialExecution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained BinaryTree SplayTree SplayOrdinary
open SplayTraversal.Physical SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:SplayLaminar.Mixed.PartialExecution)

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

theorem all_leaf_bill {Q A:Tree} (sub:WholeSubtree Q E.skeleton.input) (top:Top A Q) (h:Nat) :
    2^h*(∑i∈E.skeleton.pieceRows A,(E.coreColors A i).card) ≤
      ((forksOf A).card+1)*
        (2^h*(2*(Retained.keys A).card+1) + 2*Center.pay h (2*(Retained.keys A).card+1)
          (E.skeleton.pieceRows A).card (∑i∈E.skeleton.pieceRows A,(Gap.receiverSet E.initial E.word i).card) (∑i∈E.skeleton.pieceRows A,(E.truePath i).length)) := by
  obtain ⟨a,b,_,window⟩:=E.skeleton.subtree_window sub
  let W:=fun t:Fin E.skeleton.dates=>insert t (E.skeleton.centerRows (E.skeleton.word t) a t)
  let f:=fun i:Fin E.skeleton.dates=>(E.coreColors A i).card
  have cov:∀i∈E.skeleton.pieceRows A,∃t∈E.skeleton.leafDates A,i∈W t:=by
    intro i im
    have ia:= (mem_filter.1 im).2
    have iq:=top.retains ia
    have qr:=(same_requests _ _).mem_iff.mp ((E.skeleton.subtree_row_mem sub i).mpr iq)
    obtain ⟨c,cl,cq⟩:=Center.tip_below top (subtree_bst E.skeleton.inputBST sub) qr ia
    have ca:=Center.tip_mem cl
    obtain ⟨k,kt,ck⟩:=E.skeleton.query_date (sub.key_mem (top.retains ca))
    let t:Fin E.skeleton.dates:=⟨k,kt⟩
    have wt:E.skeleton.word t=c:=ck
    refine ⟨t,mem_filter.2 ⟨mem_univ _,wt ▸ cl⟩,?_⟩
    rcases lt_trichotomy i t with earlier|same|later
    · apply mem_insert_of_mem
      have iw:=(during_mem.1 ((window i).2 iq)).1
      exact mem_filter.2 ⟨during_mem.2 ⟨iw,earlier⟩,wt ▸ E.skeleton.subtree_in_component i cq⟩
    · exact same ▸ mem_insert_self ..
    · apply ((E.skeleton.after later i.isLt).1 ?_).elim
      change E.skeleton.word t∈(E.skeleton.row i.val).tree
      rwa [wt]
  have per (t:Fin E.skeleton.dates) (tm:t∈E.skeleton.leafDates A) :
      2^h*(∑i∈W t,f i)≤2^h*(2*(Retained.keys A).card+1)+
        2*Center.pay h (2*(Retained.keys A).card+1) (E.skeleton.pieceRows A).card
          (∑i∈E.skeleton.pieceRows A,(Gap.receiverSet E.initial E.word i).card) (∑i∈E.skeleton.pieceRows A,(E.truePath i).length) := by
    have notSelf:t∉E.skeleton.centerRows (E.skeleton.word t) a t := by
      intro bad
      have n: t.val<t.val:=(during_mem.mp (mem_filter.1 bad).1).2
      omega
    change 2^h*(∑i∈insert t _,f i)≤_
    rw [sum_insert notSelf,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (E.coreColor_bound _ _))
      (E.center_bill sub top window t (Center.tip_mem (mem_filter.1 tm).2) h)
  have groups:=E.skeleton.leaf_count (top.ordered (subtree_bst E.skeleton.inputBST sub))
  calc
    _ ≤ 2^h*(∑t∈E.skeleton.leafDates A,∑i∈W t,f i):=Nat.mul_le_mul_left _ (many_windows _ _ _ _ cov)
    _ = ∑t∈E.skeleton.leafDates A,2^h*(∑i∈W t,f i):=mul_sum ..
    _ ≤ ∑_∈E.skeleton.leafDates A,_ :=sum_le_sum per
    _ ≤ _:=by simp only [sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ groups

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.all_leaf_bill
