import SplayLaminar.SparseFarRows

/-! The entire dynamic far-side account for a nonexhaustive run, on
either orientation of one atom. The row and its original time are fixed
throughout; changing the near boundary requires an actual near transition. -/
namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

theorem sparse_proper_far_visits {n hi : Nat} {T : BinaryTree Nat} (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T)
    (injective : Function.Injective w) (lo : Fin (n+1)→Nat)
    (a b : Fin (n+1)) (ab : a≤b)
    (bounds : ∀i∈during a b,lo i.castSucc≤hi)
    (future : ∀i∈during a b,hi<w i→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (leftIdle : ∀i∈during a b,w i<lo i.castSucc→ rowHits T w i (lo i.castSucc) hi=[])
    (exterior : ∀i∈during a b,(w i<lo i.castSucc ∨ hi<w i) → lo i.succ=lo i.castSucc)
    (own : ∀i∈during a b,lo i.castSucc≤w i→w i≤hi→lo i.succ=w i+1 ∧
      ∃m : NearMatch,m.before=clip (w i) hi (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    (∑i∈during a b,if hi<w i then (rowHits T w i (lo i.castSucc) hi).length else 0)≤
      3*(T.toKeyList.filter (inRange (lo a) hi)).length+
        (∑i∈during a b,if hi<w i then 7*positive T w i (lo i.castSucc) hi+(localReceipts T w i (lo i.castSucc) hi).card
          else if lo i.castSucc≤w i then 5 else 0) := by
  let hold := fun t=>farReserve T w t (lo t) hi
  let volume := fun i=>if hi<w i then (rowHits T w i (lo i.castSucc) hi).length else 0
  let charge := fun i=>if hi<w i then 7*positive T w i (lo i.castSucc) hi+(localReceipts T w i (lo i.castSucc) hi).card
    else if lo i.castSucc≤w i then 5 else 0
  have step (i : Fin n) (inPeriod : i∈during a b) : volume i+hold i.succ≤hold i.castSucc+charge i := by
    dsimp only [volume,hold,charge]
    by_cases right : hi<w i
    · simp only [if_pos right,exterior i inPeriod (.inr right)]
      simpa only [Nat.add_assoc] using sparse_far_row w bst has injective (bounds i inPeriod) i right (future i inPeriod right)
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


def SparseProperLeftVisits : Prop :=
  ∀{n lo : Nat} {T : BinaryTree Nat} (N : Nat) (w : Fin n → Nat)
    (_bst : T.IsBST) (_has : ∀i,w i∈T)
    (_injective : Function.Injective w)
    (_bound : ∀k∈T,k≤N) (_loN : lo≤N) (hi : Fin (n+1) → Nat)
    (a b : Fin (n+1)) (_ab : a≤b)
    (_bounds : ∀i∈during a b,lo≤hi i.castSucc)
    (_future : ∀i∈during a b,w i<lo → ∀y∈rowHits T w i lo (hi i.castSucc),InComponent w i y)
    (_rightIdle : ∀i∈during a b,hi i.castSucc<w i → rowHits T w i lo (hi i.castSucc)=[])
    (_exterior : ∀i∈during a b,(w i<lo ∨ hi i.castSucc<w i) → hi i.succ=hi i.castSucc)
    (_own : ∀i∈during a b,lo≤w i → w i≤hi i.castSucc → hi i.succ=w i-1 ∧ 0<w i ∧
       ∃m : NearMatch,m.before=clip (N-w i) (N-lo) (invT N (splaySeq T w i.castSucc)) ∧
         m.after=clip (N-w i+1) (N-lo) (invT N (splaySeq T w i.succ))),
    (∑i∈during a b,if w i<lo then (rowHits T w i lo (hi i.castSucc)).length else 0)≤
      3*(T.toKeyList.filter (inRange lo (hi a))).length+
        (∑i∈during a b,if w i<lo then 7*positive T w i lo (hi i.castSucc)+(localReceipts T w i lo (hi i.castSucc)).card
          else if w i≤hi i.castSucc then 5 else 0)

theorem sparse_proper_left_visits : SparseProperLeftVisits := by
  intro n lo T N w bst has injective bounded loN hi a b ab bounds future idle exterior own
  let hold:=fun t=>leftFarReserve T w t lo (hi t)
  let volume:=fun i=>if w i<lo then (rowHits T w i lo (hi i.castSucc)).length else 0
  let charge:=fun i=>if w i<lo then 7*positive T w i lo (hi i.castSucc)+(localReceipts T w i lo (hi i.castSucc)).card
    else if w i≤hi i.castSucc then 5 else 0
  have step (i : Fin n) (im : i∈during a b) : volume i+hold i.succ≤hold i.castSucc+charge i := by
    dsimp only [volume,hold,charge]
    by_cases left : w i<lo
    · simp only [if_pos left,exterior i im (.inl left)]
      simpa only [Nat.add_assoc] using sparse_left_far_row w bst has injective (bounds i im) i left (future i im left)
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

#print axioms sparse_proper_far_visits
#print axioms sparse_proper_left_visits
end
end SplayLaminar.Arm
