import SplayLaminar.PacketLeftInput
import SplayLaminar.PacketMirrorFees

namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open SplayLaminar.Packet DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

theorem left_packet_input {c l h N : Nat} {s u : Fin E.dates} (span : E.Span c l h)
    (start : E.atom (E.word s)=c) (endpt : E.Below c u) (a b : Fin (E.dates+1))
    (ab : a≤b) (sa : s.val≤a.val) (bu : b.val≤u.val+1)
    (cap : ∀y∈E.initial,y≤N) (high : h≤N) :
    Proper (invT N E.initial) (fun i=>N-E.word i) (fun t=>N-E.fall c h t.val) (N-l) a b := by
  let cut:=fun t : Fin (E.dates+1)=>E.fall c h t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i≤u:=Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c then min (cut i.castSucc) (E.word i-1) else cut i.castSucc):=rfl
  apply Mirror.max_packet E.initialBST E.present E.skeleton.word_injective cap l cut (span.1.trans high)
    (fun i=>(E.falling_top ..).trans high) a b ab
  · intro i im
    obtain ⟨y,live,hit⟩:=endpt.2
    have early:=E.alive_before (time i im) live
    have range:=(E.falling_live span endpt (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 early
    exact range.1.trans range.2
  · intro i im _ y ym
    obtain ⟨hit,live⟩:=(E.falling_hit span endpt (time i im)).1 ym
    exact E.true_hit_of_live live hit
  · intro i im
    exact E.falling_idle span endpt start (sa.trans (during_mem.1 im).1) (time i im)
  · intro i im out
    have no:E.atom (E.word i)≠c:=fun own=>by
      have data:=(E.falling_own span endpt (time i im)).1 own
      change l≤E.word i ∧ E.word i≤cut i.castSucc at data
      omega
    exact (moves i).trans (ite_eq_right no)
  · intro i im lower upper
    have own:=(E.falling_own span endpt (time i im)).2 ⟨lower,upper⟩
    obtain ⟨⟨v,vm⟩,_⟩:=E.next_left endpt own (time i im)
    have all:v∈(E.skeleton.row i.val).tree:=mem_node_iff.2 (.inr (.inl vm))
    have low:v<E.word i:=((E.skeleton.source_side i.isLt all).1).2 vm
    exact ⟨(moves i).trans ((ite_eq_left own).trans (min_eq_right ((Nat.sub_le _ _).trans upper))),
      (Nat.zero_le v).trans_lt low⟩

end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.left_packet_input
