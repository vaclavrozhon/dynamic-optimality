import SplayLaminar.PacketSparseLeft
import SplayLaminar.SparseTailRows

/-! A terminal atom with queries at both ends decomposes into the same
two native sweeps around its last pivot. The pivot itself stays alive. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
open SplayLaminar.Packet DequeSplay.StaticPath
noncomputable section
variable (E : PartialExecution)

theorem lower_tail_packet {c l h : Nat} {k : Fin E.dates} (span : E.Span c l h)
    (last : E.atom (E.word k)=c) (a b : Fin (E.dates+1)) (ab : a≤b) (bk : b.val≤k.val)
    (inner : ∀i∈during a b,E.Internal c i) :
    Proper E.initial E.word (fun t=>E.tailLo c (E.word k) l t.val) (E.word k) a b := by
  let cut:=fun t : Fin (E.dates+1)=>E.tailLo c (E.word k) l t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i<k:=(during_mem.1 im).2.trans_le bk
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c ∧ E.word i<E.word k then max (cut i.castSucc) (E.word i+1) else cut i.castSucc):=rfl
  refine ⟨E.initialBST,E.present,E.skeleton.word_injective,ab,?_,?_,?_,?_,?_⟩
  · exact fun i im=>(E.center_live span last (time i im).le).1
  · exact fun i im=>E.tail_min_idle span last (time i im) (inner i im)
  · intro i im out
    apply (moves i).trans (ite_eq_right ?_)
    intro both
    have limits:=(E.tail_min_iff span last (time i im)).1 both
    change cut i.castSucc≤E.word i ∧ E.word i≤E.word k at limits
    change E.word i<cut i.castSucc ∨ E.word k<E.word i at out
    omega
  · intro i im lb ub
    have own:=(E.tail_min_iff span last (time i im)).2 ⟨lb,ub⟩
    exact (moves i).trans ((ite_eq_left own).trans (max_eq_right (lb.trans (Nat.le_succ _))))
  · intro i im _ y ym
    obtain ⟨raw,live,_⟩:= (E.lower_hits span last (time i im).le).1 ym
    exact E.true_hit_of_live live raw

theorem upper_tail_packet {c l h N : Nat} {k : Fin E.dates} (span : E.Span c l h)
    (last : E.atom (E.word k)=c) (a b : Fin (E.dates+1)) (ab : a≤b) (bk : b.val≤k.val)
    (inner : ∀i∈during a b,E.Internal c i) (cap : ∀y∈E.initial,y≤N) (high : h≤N) :
    Proper (invT N E.initial) (fun i=>N-E.word i) (fun t=>N-E.tailHi c (E.word k) h t.val) (N-E.word k) a b := by
  let cut:=fun t : Fin (E.dates+1)=>E.tailHi c (E.word k) h t.val
  have time (i : Fin E.dates) (im:i∈during a b) : i<k:=(during_mem.1 im).2.trans_le bk
  have center:=(span.2 (E.word k) (E.present k)).1 last
  have moves (i : Fin E.dates) : cut i.succ=(if E.atom (E.word i)=c ∧ E.word k<E.word i then min (cut i.castSucc) (E.word i-1) else cut i.castSucc):=rfl
  apply Mirror.max_packet E.initialBST E.present E.skeleton.word_injective cap (E.word k) cut
    (center.2.trans high) (fun i=>(E.tail_bases c (E.word k) l h i.val).2.trans high) a b ab
  · exact fun i im=>(E.center_live span last (time i im).le).2
  · intro i im _ y ym
    obtain ⟨raw,live,_⟩:=(E.upper_hits span last (time i im).le).1 ym
    exact E.true_hit_of_live live raw
  · exact fun i im=>E.tail_max_idle span last (time i im) (inner i im)
  · intro i im out
    apply (moves i).trans (ite_eq_right ?_)
    intro both
    have limits:=(E.tail_max_iff span last (time i im)).1 both
    change E.word k≤E.word i ∧ E.word i≤cut i.castSucc at limits
    omega
  · intro i im lb ub
    have own:=(E.tail_max_iff span last (time i im)).2 ⟨lb,ub⟩
    exact ⟨(moves i).trans ((ite_eq_left own).trans (min_eq_right ((Nat.sub_le _ _).trans ub))),
      (Nat.zero_le _).trans_lt own.2⟩
end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.lower_tail_packet
#print axioms SplayLaminar.Preorder.PartialExecution.upper_tail_packet
