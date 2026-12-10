import SplayLaminar.OwnReserve
import SplayTraversal.FringeSingleSpan
import Mathlib.Tactic

/-! End-to-end finite pricing of the actual exterior visits interleaved
with own min pivots and arbitrary irrelevant physical searches. Only
the proper-phase births of the scalar reserve are counted. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem twice_reverse (t : Tree) : reverseTree (reverseTree t)=t := by
  induction t <;> simp_all [reverseTree]

theorem quiet_shape {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (has : x∈T)
    (out : x<lo ∨ hi<x) (bounds : lo≤hi) (empty : hitsIn lo hi T x=[]) :
    clip lo hi T=clip lo hi (splay T x) := by
  obtain ⟨m,pre,post,_,hits⟩ := scene_match T bst has out bounds
  have eq := nonempty_far m (hits.trans empty)
  rw [pre,post] at eq
  unfold sided at eq
  by_cases small : x<lo
  · simp only [ite_eq_left small] at eq
    simpa only [twice_reverse] using congrArg reverseTree eq
  · simpa [small] using eq

theorem quiet_reserve {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (i : Fin n) (bounds : lo≤hi) (out : w i<lo ∨ hi<w i)
    (empty : rowHits T w i lo hi=[]) :
    farReserve T w i.succ lo hi ≤ farReserve T w i.castSucc lo hi := by
  have eq : clip lo hi (splaySeq T w i.castSucc)=clip lo hi (splaySeq T w i.succ) := by
    rw [splaySeq_succ]
    exact quiet_shape _ (seq_bst bst _ _) (seq_member (has i) _ _) out bounds empty
  have sub : unmarkedFar T w i.succ lo hi⊆unmarkedFar T w i.castSucc lo hi := by
    intro y ym
    obtain ⟨here,no⟩ := mem_filter.1 ym
    refine mem_filter.2 ⟨eq ▸ here,?_⟩
    intro was
    apply no (carry_mark w bst has was _)
    intro touch
    have range := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 here))
    have hit : y∈rowHits T w i lo hi := List.mem_filter.2 ⟨touch,by simpa [inRange] using range⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  have bad := card_le_card sub
  unfold farReserve
  rw [eq]
  exact Nat.add_le_add_left bad _

theorem reserve_population {n : Nat} (T : BinaryTree Nat) (w : Fin n→Nat) (bst : T.IsBST)
    (a : Fin (n+1)) (lo hi : Nat) :
    farReserve T w a lo hi≤3*(T.toKeyList.filter (inRange lo hi)).length := by
  let t := clip lo hi (splaySeq T w a)
  have right := (right_sublist t).length_le
  have only : unmarkedFar T w a lo hi⊆t.inorder.toFinset := by
    intro y ym
    exact List.mem_toFinset.2 ((spine_members t).2 y (List.mem_toFinset.1 (mem_filter.1 ym).1))
  have names := (card_le_card only).trans (List.toFinset_card_le ..)
  have original : t.inorder=T.toKeyList.filter (inRange lo hi) := (clip_filter _ (seq_bst bst _ _) lo hi).trans (by rw [seq_keys])
  change 2*(rightSpine t).length+_≤_
  rw [←original]
  omega

/-- Rows outside the surviving interval and genuine minimum deletions
are interpreted on the same actual physical timeline. The interval's
left cutoff advances exactly on own minimum rows. -/
theorem proper_far_visits {n hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀x∈T,∃i,w i=x)
    (av : Avoid231 w) (injective : Function.Injective w) (lo : Fin (n+1)→Nat)
    (a b : Fin (n+1)) (ab : a≤b)
    (bounds : ∀i∈during a b,lo i.castSucc≤hi)
    (future : ∀i∈during a b,hi<w i→∀y∈rowHits T w i (lo i.castSucc) hi,∃d : Fin n,i<d ∧ w d=y)
    (leftIdle : ∀i∈during a b,w i<lo i.castSucc→ rowHits T w i (lo i.castSucc) hi=[])
    (exterior : ∀i∈during a b,(w i<lo i.castSucc ∨ hi<w i) → lo i.succ=lo i.castSucc)
    (own : ∀i∈during a b,lo i.castSucc≤w i→w i≤hi→lo i.succ=w i+1 ∧
      ∃m : NearMatch,m.before=clip (w i) hi (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    (∑i∈during a b,if hi<w i then (rowHits T w i (lo i.castSucc) hi).length else 0)≤
      3*(T.toKeyList.filter (inRange (lo a) hi)).length+
        (∑i∈during a b,if hi<w i then 7*positive T w i (lo i.castSucc) hi+(receiptKeys T w i (lo i.castSucc) hi).card
          else if lo i.castSucc≤w i then 5 else 0) := by
  let hold := fun t=>farReserve T w t (lo t) hi
  let volume := fun i=>if hi<w i then (rowHits T w i (lo i.castSucc) hi).length else 0
  let charge := fun i=>if hi<w i then 7*positive T w i (lo i.castSucc) hi+(receiptKeys T w i (lo i.castSucc) hi).card
    else if lo i.castSucc≤w i then 5 else 0
  have step (i : Fin n) (inPeriod : i∈during a b) : volume i+hold i.succ≤hold i.castSucc+charge i := by
    dsimp only [volume,hold,charge]
    by_cases right : hi<w i
    · simp only [if_pos right,exterior i inPeriod (.inr right)]
      simpa only [Nat.add_assoc] using far_row w bst has exhaustive av injective (bounds i inPeriod) i right (future i inPeriod right)
    · simp only [if_neg right,Nat.zero_add]
      by_cases low : w i<lo i.castSucc
      · simp only [if_neg low.not_ge,Nat.add_zero,exterior i inPeriod (.inl low)]
        exact quiet_reserve w bst has i (bounds i inPeriod) (.inl low) (leftIdle i inPeriod low)
      · obtain ⟨adv,m,pre,post⟩ := own i inPeriod (Nat.le_of_not_gt low) (Nat.le_of_not_gt right)
        simp only [if_pos (Nat.le_of_not_gt low),adv]
        exact own_reserve w bst has i (Nat.le_of_not_gt low) (Nat.le_of_not_gt right) m pre post
  have total := time_telescope volume charge hold a b ab step
  have initial : hold a≤3*(T.toKeyList.filter (inRange (lo a) hi)).length := reserve_population T w bst a _ _
  change (∑i∈during a b,volume i)≤_+(∑i∈during a b,charge i)
  omega

#print axioms proper_far_visits
end
end SplayLaminar.Arm
