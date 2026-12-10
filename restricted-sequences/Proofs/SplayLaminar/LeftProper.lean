import SplayLaminar.MaxReserve
import SplayLaminar.LeftProperType
import Mathlib.Tactic

/-! Pricing all left exterior searches and all intervening maximum
deletions on an original directed preorder trace. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem quiet_left_reserve {n lo hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (i : Fin n) (bounds : lo≤hi) (out : w i<lo ∨ hi<w i)
    (empty : rowHits T w i lo hi=[]) :
    leftFarReserve T w i.succ lo hi ≤ leftFarReserve T w i.castSucc lo hi := by
  have eq : clip lo hi (splaySeq T w i.castSucc)=clip lo hi (splaySeq T w i.succ) := by
    rw [splaySeq_succ]
    exact quiet_shape _ (seq_bst bst _ _) (seq_member (has i) _ _) out bounds empty
  have sub : unmarkedLeftFar T w i.succ lo hi⊆unmarkedLeftFar T w i.castSucc lo hi := by
    intro y ym
    obtain ⟨here,no⟩:=mem_filter.1 ym
    refine mem_filter.2 ⟨eq ▸ here,?_⟩
    intro was
    apply no (carry_mark w bst has was _)
    intro touch
    have range:=clip_range lo hi _ y ((spine_members _).1 _ (mem_leftFarSet.1 here))
    have hit:y∈rowHits T w i lo hi:=List.mem_filter.2 ⟨touch,by simpa [inRange] using range⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  have bad:=card_le_card sub
  unfold leftFarReserve
  rw [eq]
  exact Nat.add_le_add_left bad _

theorem left_reserve_population {n : Nat} (T : BinaryTree Nat) (w : Fin n→Nat) (bst : T.IsBST)
    (a : Fin (n+1)) (lo hi : Nat) :
    leftFarReserve T w a lo hi≤3*(T.toKeyList.filter (inRange lo hi)).length := by
  let t:=clip lo hi (splaySeq T w a)
  have spine : (SplayTraversal.Fringe.leftSpine t).length≤t.inorder.length:=by
    simpa [reverse_inorder] using (right_sublist (reverseTree t)).length_le
  have names:unmarkedLeftFar T w a lo hi⊆t.inorder.toFinset := by
    intro y ym
    exact List.mem_toFinset.2 ((spine_members t).1 _ (mem_leftFarSet.1 (mem_filter.1 ym).1))
  have card:=(card_le_card names).trans (List.toFinset_card_le ..)
  have before : t.inorder=T.toKeyList.filter (inRange lo hi) := (clip_filter _ (seq_bst bst _ _) lo hi).trans (by rw [seq_keys])
  change 2*(SplayTraversal.Fringe.rightSpine (reverseTree t)).length+_≤_
  rw [right_reverse,←before]
  omega

theorem proper_left_visits : ProperLeftVisits := by
  intro n lo T N w bst has exhaustive av injective bounded loN hi a b ab bounds future idle exterior own
  let hold:=fun t=>leftFarReserve T w t lo (hi t)
  let volume:=fun i=>if w i<lo then (rowHits T w i lo (hi i.castSucc)).length else 0
  let charge:=fun i=>if w i<lo then 7*positive T w i lo (hi i.castSucc)+(receiptKeys T w i lo (hi i.castSucc)).card
    else if w i≤hi i.castSucc then 5 else 0
  have step (i : Fin n) (im : i∈during a b) : volume i+hold i.succ≤hold i.castSucc+charge i := by
    dsimp only [volume,hold,charge]
    by_cases left : w i<lo
    · simp only [if_pos left,exterior i im (.inl left)]
      simpa only [Nat.add_assoc] using left_far_row w bst has exhaustive av injective (bounds i im) i left (future i im left)
    · simp only [if_neg left,Nat.zero_add]
      by_cases high : hi i.castSucc<w i
      · simp only [if_neg high.not_ge,Nat.add_zero,exterior i im (.inr high)]
        exact quiet_left_reserve w bst has i (bounds i im) (.inr high) (idle i im high)
      · obtain ⟨adv,pos,m,pre,post⟩:=own i im (Nat.le_of_not_gt left) (Nat.le_of_not_gt high)
        simp only [if_pos (Nat.le_of_not_gt high),adv]
        exact max_reserve w bst has bounded i (Nat.le_of_not_gt left) (Nat.le_of_not_gt high) pos m pre post
  have total:=time_telescope volume charge hold a b ab step
  have initial:hold a≤3*(T.toKeyList.filter (inRange lo (hi a))).length:=left_reserve_population T w bst a _ _
  change (∑i∈during a b,volume i)≤_+(∑i∈during a b,charge i)
  omega

#print axioms proper_left_visits
end
end SplayLaminar.Arm
