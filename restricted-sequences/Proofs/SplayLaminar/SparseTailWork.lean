import SplayLaminar.SparseProperRows
import SplayLaminar.SparseTailRows

namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

theorem lower_tail_work {C c l h : Nat} (arm : ArmWord.Summable C) {k : Fin E.dates}
    (span : E.Span c l h) (last : E.atom (E.word k)=c) (a b : Fin (E.dates+1))
    (ab : a≤b) (bk : b.val≤k.val) (inner : ∀i∈during a b,E.Internal c i) :
    (∑i∈during a b,(rowHits E.initial E.word i (E.tailLo c (E.word k) l i.val) (E.word k)).length)≤(32*C+1)*E.budget c := by
  let cut:=fun t : Fin (E.dates+1)=>E.tailLo c (E.word k) l t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i<k:=((during_mem.1 im).2.trans_le bk)
  have center:=(span.2 (E.word k) (E.present k)).1 last
  have only (i : Fin E.dates) (im:i∈during a b) (y : Nat) (hit:y∈rowHits E.initial E.word i (cut i.castSucc) (E.word k)) : y∈E.liveNames c i := by
    obtain ⟨raw,live,_⟩:=(E.lower_hits span last (time i im).le).1 hit
    exact E.mem_live.2 ⟨raw,live⟩
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c ∧ E.word i<E.word k then max (cut i.castSucc) (E.word i+1) else cut i.castSucc):=rfl
  have raw:=ArmWord.sparse_min_block arm E.initial E.word E.initialBST E.present E.skeleton.word_injective
    cut E.ownBill (E.toll c) a b ab (fun i im=>(E.center_live span last (time i im).le).1)
    (fun i im _ y ym=>let ⟨hit,live⟩:=E.mem_live.1 (only i im y ym); E.true_hit_of_live live hit)
    (fun i im=>E.tail_min_idle span last (time i im) (inner i im))
    (fun i im out=>by
      apply (moves i).trans (ite_eq_right ?_)
      intro both
      have limits:=(E.tail_min_iff span last (time i im)).1 both
      change cut i.castSucc≤E.word i ∧ E.word i≤E.word k at limits
      omega)
    (fun i im lb ub=>by
      have own:=(E.tail_min_iff span last (time i im)).2 ⟨lb,ub⟩
      have empty : ∀v,v∉(E.skeleton.row i.val).left:=by
        rcases E.tail_turn own.1 last (time i im) with ⟨_,_,no⟩|⟨against,_⟩
        · exact no
        · exact (lt_asymm own.2 against).elim
      obtain ⟨m,pre,post,name,tax⟩:=E.near_min ub empty
      rw [moves,ite_eq_left own,max_eq_right (lb.trans (Nat.le_succ _))]
      exact ⟨rfl,m,pre,by rw [splaySeq_succ];exact post,name,tax⟩)
    (fun i im=>by
      split
      · exact E.pay_far c i (only i im)
      · rename_i above
        split
        · rename_i lb
          exact E.pay_near ((E.tail_min_iff span last (time i im)).2 ⟨lb,not_lt.1 above⟩).1
        · exact Nat.zero_le _)
  exact raw.trans (Nat.mul_le_mul_left _ (E.spend (c:=c) (l:=cut a) (h:=E.word k) _
    (fun y ym ly yh=>(span.2 y ym).2 ⟨(E.tail_bases c (E.word k) l h a.val).1.trans ly,yh.trans center.2⟩)))

theorem upper_tail_work {C c l h : Nat} (arm : ArmWord.Summable C) {k : Fin E.dates}
    (span : E.Span c l h) (last : E.atom (E.word k)=c) (a b : Fin (E.dates+1))
    (ab : a≤b) (bk : b.val≤k.val) (inner : ∀i∈during a b,E.Internal c i) :
    (∑i∈during a b,(rowHits E.initial E.word i (E.word k) (E.tailHi c (E.word k) h i.val)).length)≤(32*C+1)*E.budget c := by
  let cut:=fun t : Fin (E.dates+1)=>E.tailHi c (E.word k) h t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i<k:=((during_mem.1 im).2.trans_le bk)
  have center:=(span.2 (E.word k) (E.present k)).1 last
  let N:=E.initial.toKeyList.sum+h
  have cap (v : Nat) (hm:v∈E.initial) : v≤N:=(List.single_le_sum (fun a _=>Nat.zero_le a) _ (mem_iff_mem_toKeyList.1 hm)).trans (Nat.le_add_right _ _)
  have headroom : h≤N:=Nat.le_add_left .. 
  have only (i : Fin E.dates) (im:i∈during a b) (y : Nat) (hit:y∈rowHits E.initial E.word i (E.word k) (cut i.castSucc)) : y∈E.liveNames c i := by
    obtain ⟨raw,live,_⟩:=(E.upper_hits span last (time i im).le).1 hit
    exact E.mem_live.2 ⟨raw,live⟩
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c ∧ E.word k<E.word i then min (cut i.castSucc) (E.word i-1) else cut i.castSucc):=rfl
  have raw:=ArmWord.sparse_max_block arm E.initial E.word E.initialBST E.present E.skeleton.word_injective
    cap cut E.ownBill (E.toll c) (center.2.trans headroom)
    (fun i=>(E.tail_bases c (E.word k) l h i.val).2.trans headroom) a b ab
    (fun i im=>(E.center_live span last (time i im).le).2)
    (fun i im _ y ym=>let ⟨hit,live⟩:=E.mem_live.1 (only i im y ym); E.true_hit_of_live live hit)
    (fun i im=>E.tail_max_idle span last (time i im) (inner i im))
    (fun i im out=>by
      apply (moves i).trans (ite_eq_right ?_)
      intro both
      have limits:=(E.tail_max_iff span last (time i im)).1 both
      change E.word k≤E.word i ∧ E.word i≤cut i.castSucc at limits
      omega)
    (fun i im lb ub=>by
      have own:=(E.tail_max_iff span last (time i im)).2 ⟨lb,ub⟩
      have empty : ∀v,v∉(E.skeleton.row i.val).right:=by
        rcases E.tail_turn own.1 last (time i im) with ⟨against,_⟩|⟨_,_,no⟩
        · exact (lt_asymm own.2 against).elim
        · exact no
      obtain ⟨m,pre,post,name,tax⟩:=E.near_max lb (E.cap_names N cap i) empty
      rw [moves,ite_eq_left own,min_eq_right ((Nat.sub_le _ _).trans ub)]
      exact ⟨rfl,(Nat.zero_le _).trans_lt own.2,m,pre,by rw [splaySeq_succ];exact post,name,tax⟩)
    (fun i im=>by
      split
      · exact E.pay_far c i (only i im)
      · rename_i below
        split
        · rename_i ub
          exact E.pay_near ((E.tail_max_iff span last (time i im)).2 ⟨not_lt.1 below,ub⟩).1
        · exact Nat.zero_le _)
  exact raw.trans (Nat.mul_le_mul_left _ (E.spend (c:=c) (l:=E.word k) (h:=cut a) _
    (fun y ym ly yh=>(span.2 y ym).2 ⟨center.1.trans ly,yh.trans (E.tail_bases c (E.word k) l h a.val).2⟩)))

#print axioms lower_tail_work
#print axioms upper_tail_work
end
end SplayLaminar.Preorder.PartialExecution
