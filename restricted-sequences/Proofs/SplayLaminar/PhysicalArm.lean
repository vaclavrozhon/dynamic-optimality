import SplayLaminar.ArmLedger
import Mathlib.Tactic

/-! A matched monotone arm on an actual ordinary Splay sequence, with
each far query charged its physical volume and each own minimum charged
its supplied singleton bound. Empty numeric slices are admissible. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayTraversal.Fringe SplayTraversal.Physical BinaryTree SplayTree Finset Classical
noncomputable section

theorem void_hits {lo hi : Nat} (void : hi<lo) (T : BinaryTree Nat) (y : Nat) :
    hitsIn lo hi T y=[] := by
  exact List.filter_eq_nil_iff.2 (fun z _=>by simp [inRange];omega)

theorem actual_min_block {C n : Nat} (primitive : Summable C) (T : BinaryTree Nat) (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (cut : Fin (n+1)→Nat) (hi : Nat) (ownTax : Fin n→Nat)
    (a b : Fin (n+1)) (ab : a ≤ b)
    (stable : ∀i∈during a b,(w i < cut i.castSucc ∨ hi < w i) → cut i.succ=cut i.castSucc)
    (low : ∀i∈during a b,w i < cut i.castSucc → rowHits T w i (cut i.castSucc) hi=[])
    (own : ∀i∈during a b,cut i.castSucc ≤ w i → w i ≤ hi → cut i.succ=w i+1 ∧
      ∃m : NearMatch,m.before=clip (w i) hi (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) hi (splaySeq T w i.succ) ∧ m.sourceName=w i ∧ m.singles ≤ ownTax i) :
    (∑i∈during a b,(rowHits T w i (cut i.castSucc) hi).length) ≤ (32*C+1)*
      ((T.toKeyList.filter (inRange (cut a) hi)).length+
        ∑i∈during a b,if hi<w i then (rowHits T w i (cut i.castSucc) hi).length else
          if cut i.castSucc≤w i then ownTax i else 0) := by
  let state := fun t : Fin (n+1)=>clip (cut t) hi (splaySeq T w t)
  let work := fun i=>(rowHits T w i (cut i.castSucc) hi).length
  let bill := fun i=>if hi<w i then work i else if cut i.castSucc ≤ w i then ownTax i else 0
  have each (i : Fin n) (im : i∈during a b) : Ledger (state i.castSucc) (state i.succ) (work i) (bill i) := by
    let lo :=cut i.castSucc
    let tree :=splaySeq T w i.castSucc
    have ord := seq_bst bst w i.castSucc
    have mem := seq_member (has i) w i.castSucc
    by_cases right : hi<w i
    · have move := stable i im (.inr right)
      have samebill : bill i=work i := ite_eq_left right
      rw [samebill]
      by_cases active : lo≤hi
      · obtain ⟨m,pre,post,_,hits⟩ := genuine_tape_right tree ord mem right active
        have row := ledger_far m
        rw [pre,post,hits] at row
        dsimp only [state,work]
        rw [move,splaySeq_succ]
        exact row
      · have void : hi<lo := Nat.lt_of_not_ge active
        have raw : work i=0 := by change (hitsIn lo hi tree (w i)).length=0;rw [void_hits void];rfl
        rw [raw]
        dsimp only [state]
        rw [move,clip_void void,clip_void void]
        exact ledger_quiet _
    · by_cases left : w i < lo
      · have empty := low i im left
        have move := stable i im (.inl left)
        have zero : work i=0 := congrArg List.length empty
        have nocharge : bill i=0 := by simp [bill,right,show ¬cut i.castSucc ≤ w i from left.not_ge]
        rw [zero,nocharge]
        dsimp only [state]
        rw [move,splaySeq_succ]
        by_cases active : lo≤hi
        · have same := Arm.quiet_shape tree ord mem (.inl left) active empty
          exact same ▸ ledger_quiet (clip lo hi tree)
        · have void := Nat.lt_of_not_ge active
          rw [clip_void void,clip_void void]
          exact ledger_quiet _
      · have lower : lo≤w i := Nat.le_of_not_gt left
        have cap := Nat.le_of_not_gt right
        obtain ⟨move,m,pre,post,_,holes⟩ := own i im lower cap
        have qty : (hitsIn (w i) hi tree (w i)).length=2*m.pairs+m.singles+1 := by
          rw [own_left tree ord mem cap,←pre,near_spine]
          exact SplayLaminar.Preorder.near_price m
        have shaped : m.after=clip (w i+1) hi (splay tree (w i)) := by rwa [splaySeq_succ] at post
        have billEq : bill i=ownTax i := by simp [bill,right,show cut i.castSucc ≤ w i from lower]
        rw [billEq]
        dsimp only [state,work]
        rw [move,splaySeq_succ]
        exact ledger_le (own_ledger tree ord lower m pre shaped qty) holes
  have ord := clip_order (cut a) hi _ (seq_bst bst w a)
  have paid := volume primitive state work bill a b ab ord each
  have size : (state a).inorder.length=(T.toKeyList.filter (inRange (cut a) hi)).length := by
    dsimp only [state]
    rw [clip_filter _ (seq_bst bst w a),seq_keys]
  let N := (T.toKeyList.filter (inRange (cut a) hi)).length
  let B := ∑i∈during a b,bill i
  rw [size] at paid
  change (∑i∈during a b,work i)≤(32*C+1)*(N+B)
  have upper : (16*C+1)*(N+B)+16*C*N ≤ (32*C+1)*(N+B) := by
    have eq : (32*C+1)*(N+B)=(16*C+1)*(N+B)+16*C*N+16*C*B := by ring
    rw [eq];omega
  exact paid.trans upper

#print axioms actual_min_block
end
end SplayLaminar.ArmWord
