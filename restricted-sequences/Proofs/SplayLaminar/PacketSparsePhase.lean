import SplayLaminar.SparseProperRows
import SplayLaminar.PacketMarkedFar

/-! A genuine rightward proper phase of an arbitrary sparse preorder
supplies all hypotheses of the color and marked-gap estimates. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open SplayLaminar.Packet
noncomputable section
variable (E : PartialExecution)

theorem right_packet_input {c l h : Nat} {s u : Fin E.dates} (span : E.Span c l h)
    (start : E.atom (E.word s)=c) (endpt : E.Above c u) (a b : Fin (E.dates+1))
    (ab : a≤b) (sa : s.val≤a.val) (bu : b.val≤u.val+1) :
    Proper E.initial E.word (fun t=>E.rise c l t.val) h a b := by
  let cut:=fun t : Fin (E.dates+1)=>E.rise c l t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i≤u:=Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c then max (cut i.castSucc) (E.word i+1) else cut i.castSucc):=rfl
  refine ⟨E.initialBST,E.present,E.skeleton.word_injective,ab,?_,?_,?_,?_,?_⟩
  · intro i im
    obtain ⟨y,live,hit⟩:=endpt.2
    have early:=E.alive_before (time i im) live
    have range:=(E.rising_live span endpt (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 early
    exact range.1.trans range.2
  · intro i im
    exact E.rising_idle span endpt start (sa.trans (during_mem.1 im).1) (time i im)
  · intro i im out
    change E.word i<E.rise c l i.val ∨ h<E.word i at out
    have no:E.atom (E.word i)≠c:=fun own=>by
      have data:=(E.rising_own span endpt (time i im)).1 own
      omega
    exact (moves i).trans (ite_eq_right no)
  · intro i im lower upper
    have own:=(E.rising_own span endpt (time i im)).2 ⟨lower,upper⟩
    exact (moves i).trans ((ite_eq_left own).trans (max_eq_right (lower.trans (Nat.le_succ _))))
  · intro i im _ y ym
    obtain ⟨hit,live⟩ := (E.rising_hit span endpt (time i im)).1 ym
    exact E.true_hit_of_live live hit

end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.right_packet_input
