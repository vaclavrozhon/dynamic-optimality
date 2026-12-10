import SplayLaminar.SparseProperRows

namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

theorem true_right_phase {C c l h : Nat} (arm : ArmWord.Summable C) {s u : Fin E.dates}
    (span : E.Span c l h) (start : E.atom (E.word s)=c) (endpt : E.Above c u)
    (a b : Fin (E.dates+1)) (ab : a≤b) (sa : s.val≤a.val) (bu : b.val≤u.val+1) :
    (∑i∈during a b,(E.liveNames c i).card)≤(32*C+1)*E.budget c := by
  let cut:=fun t : Fin (E.dates+1)=>E.rise c l t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i≤u:=Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have only (i : Fin E.dates) (im:i∈during a b) (y : Nat) :
      y∈rowHits E.initial E.word i (cut i.castSucc) h ↔ y∈E.liveNames c i :=
    (E.rising_hit span endpt (time i im)).trans E.mem_live.symm
  have bounds (i : Fin E.dates) (im:i∈during a b) : cut i.castSucc≤h := by
    obtain ⟨y,live,hit⟩:=endpt.2
    have early:=E.alive_before (time i im) live
    have range:=(E.rising_live span endpt (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 early
    exact range.1.trans range.2
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c then max (cut i.castSucc) (E.word i+1) else cut i.castSucc):=rfl
  have raw:=ArmWord.sparse_min_block arm E.initial E.word E.initialBST E.present E.skeleton.word_injective
    cut E.ownBill (E.toll c) a b ab bounds
    (fun i im _ y ym=>let ⟨hit,live⟩:= E.mem_live.1 ((only i im y).1 ym); E.true_hit_of_live live hit)
    (fun i im=>E.rising_idle span endpt start (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im out=>by
      have no:E.atom (E.word i)≠c:=fun own=>by
        have data:=(E.rising_own span endpt (time i im)).1 own
        change cut i.castSucc≤E.word i ∧ E.word i≤h at data
        omega
      exact (moves i).trans (ite_eq_right no))
    (fun i im lower upper=>by
      have own:=(E.rising_own span endpt (time i im)).2 ⟨lower,upper⟩
      obtain ⟨m,pre,post,name,tax⟩:=E.near_min upper (E.next_right endpt own (time i im)).2
      rw [moves,ite_eq_left own,max_eq_right (lower.trans (Nat.le_succ _))]
      exact ⟨rfl,m,pre,by rw [splaySeq_succ];exact post,name,tax⟩)
    (fun i im=>by
      split
      · exact E.pay_far c i (fun y m=>(only i im y).1 m)
      · rename_i inside
        split
        · rename_i lower
          exact E.pay_near ((E.rising_own span endpt (time i im)).2 ⟨lower,not_lt.1 inside⟩)
        · exact Nat.zero_le _)
  have inv:=E.spend (c:=c) (l:=cut a) (h:=h) (during a b)
    (fun y ym ly yh=>(span.2 y ym).2 ⟨(E.rising_base ..).trans ly,yh⟩)
  exact (sum_congr rfl (fun i im=>(E.live_hits (only i im)).symm)).le.trans
    (raw.trans (Nat.mul_le_mul_left _ inv))

theorem true_left_phase {C c l h : Nat} (arm : ArmWord.Summable C) {s u : Fin E.dates}
    (span : E.Span c l h) (start : E.atom (E.word s)=c) (endpt : E.Below c u)
    (a b : Fin (E.dates+1)) (ab : a≤b) (sa : s.val≤a.val) (bu : b.val≤u.val+1) :
    (∑i∈during a b,(E.liveNames c i).card)≤(32*C+1)*E.budget c := by
  let cut:=fun t : Fin (E.dates+1)=>E.fall c h t.val
  let N:=E.initial.toKeyList.sum+h
  have cap (v : Nat) (hm:v∈E.initial) : v≤N:=(List.single_le_sum (fun a _=>Nat.zero_le a) _ (mem_iff_mem_toKeyList.1 hm)).trans (Nat.le_add_right _ _)
  have headroom : h≤N:=Nat.le_add_left .. 
  have time (i : Fin E.dates) (im:i∈during a b) : i≤u:=Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have only (i : Fin E.dates) (im:i∈during a b) (y : Nat) :
      y∈rowHits E.initial E.word i l (cut i.castSucc) ↔ y∈E.liveNames c i :=
    (E.falling_hit span endpt (time i im)).trans E.mem_live.symm
  have bounds (i : Fin E.dates) (im:i∈during a b) : l≤cut i.castSucc := by
    obtain ⟨y,live,hit⟩:=endpt.2
    have range:=(E.falling_live span endpt (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 (E.alive_before (time i im) live)
    exact range.1.trans range.2
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c then min (cut i.castSucc) (E.word i-1) else cut i.castSucc):=rfl
  have raw:=ArmWord.sparse_max_block arm E.initial E.word E.initialBST E.present E.skeleton.word_injective
    cap cut E.ownBill (E.toll c) (span.1.trans headroom) (fun _=>(E.falling_top ..).trans headroom) a b ab bounds
    (fun i im _ y ym=>let ⟨hit,live⟩:= E.mem_live.1 ((only i im y).1 ym); E.true_hit_of_live live hit)
    (fun i im=>E.falling_idle span endpt start (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im out=>by
      have no:E.atom (E.word i)≠c:=fun own=>by
        have data:=(E.falling_own span endpt (time i im)).1 own
        change l≤E.word i ∧ E.word i≤cut i.castSucc at data
        omega
      exact (moves i).trans (ite_eq_right no))
    (fun i im lower upper=>by
      have own:=(E.falling_own span endpt (time i im)).2 ⟨lower,upper⟩
      obtain ⟨⟨v,vm⟩,nr⟩:=E.next_left endpt own (time i im)
      have all:v∈(E.skeleton.row i.val).tree:=mem_node_iff.2 (.inr (.inl vm))
      have low:v<E.word i:=((E.skeleton.source_side i.isLt all).1).2 vm
      have p : 0<E.word i:=(Nat.zero_le v).trans_lt low
      obtain ⟨m,pre,post,name,tax⟩:=E.near_max lower (E.cap_names N cap i) nr
      rw [moves,ite_eq_left own,min_eq_right ((Nat.sub_le _ _).trans upper)]
      exact ⟨rfl,p,m,pre,by rw [splaySeq_succ];exact post,name,tax⟩)
    (fun i im=>by
      split
      · exact E.pay_far c i (fun y m=>(only i im y).1 m)
      · rename_i inside
        split
        · rename_i upper
          exact E.pay_near ((E.falling_own span endpt (time i im)).2 ⟨not_lt.1 inside,upper⟩)
        · exact Nat.zero_le _)
  have inv:=E.spend (c:=c) (l:=l) (h:=cut a) (during a b)
    (fun y ym ly yh=>(span.2 y ym).2 ⟨ly,yh.trans (E.falling_top ..)⟩)
  exact (sum_congr rfl (fun i im=>(E.live_hits (only i im)).symm)).le.trans
    (raw.trans (Nat.mul_le_mul_left _ inv))

#print axioms true_right_phase
#print axioms true_left_phase
end
end SplayLaminar.Preorder.PartialExecution
