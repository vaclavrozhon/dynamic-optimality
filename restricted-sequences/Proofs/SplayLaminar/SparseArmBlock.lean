import SplayLaminar.SparseFarSpan
import SplayLaminar.PhysicalMaxArm

/-! The two true physical arm compilers composed with their moving
far-contour potentials. Each surviving positive far row, far receipt,
and genuine near singleton is billed once on its original date. -/
namespace SplayLaminar.ArmWord
open SplayTraversal.Physical SplayTraversal.Fringe SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed SplayLaminar.Arm Finset
noncomputable section

private theorem combine {n C : Nat} (A : Finset (Fin n)) (work : Fin n→Nat) (far near : Fin n→Bool)
    (own toll receipt : Fin n→Nat) (mass : Nat)
    (one : (∑i∈A,work i)≤(32*C+1)*(mass+(∑i∈A,if far i then work i else if near i then own i else 0)))
    (two : (∑i∈A,if far i then work i else 0)≤3*mass+
      (∑i∈A,if far i then receipt i else if near i then 5 else 0))
    (bill : ∀i∈A,(if far i then receipt i else if near i then own i+5 else 0)≤toll i) :
    (∑i∈A,work i)≤(32*C+1)*(4*mass+∑i∈A,toll i) := by
  let extra:=fun i=>if far i then 0 else if near i then own i else 0
  have split (i : Fin n) : (if far i then work i else if near i then own i else 0) =
      (if far i then work i else 0)+extra i:=by cases f:far i <;> simp [extra,f]
  have joint (i : Fin n) (im:i∈A) : (if far i then receipt i else if near i then 5 else 0)+extra i≤toll i:=by
    have b:=bill i im
    cases f:far i <;> cases g:near i <;> simp [extra,f,g] at b ⊢ <;> omega
  simp_rw [split] at one
  rw [sum_add_distrib] at one
  have both:=sum_le_sum joint
  rw [sum_add_distrib] at both
  exact one.trans (Nat.mul_le_mul_left _ (by omega))

theorem sparse_min_block {n C h : Nat} (primitive : Summable C) (T : BinaryTree Nat) (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (unique : Function.Injective w) (cut : Fin (n+1)→Nat)
    (tax toll : Fin n→Nat) (a b : Fin (n+1)) (ab:a≤b)
    (bounds : ∀i∈during a b,cut i.castSucc≤h)
    (valid : ∀i∈during a b,h<w i→∀y∈rowHits T w i (cut i.castSucc) h,InComponent w i y)
    (idle : ∀i∈during a b,w i<cut i.castSucc→ rowHits T w i (cut i.castSucc) h=[])
    (stable : ∀i∈during a b,(w i<cut i.castSucc ∨ h<w i)→cut i.succ=cut i.castSucc)
    (near : ∀i∈during a b,cut i.castSucc≤w i→w i≤h→cut i.succ=w i+1 ∧
      ∃m:NearMatch,m.before=clip (w i) h (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) h (splaySeq T w i.succ) ∧ m.sourceName=w i ∧ m.singles≤tax i)
    (bill : ∀i∈during a b,(if h<w i then 7*positive T w i (cut i.castSucc) h+(localReceipts T w i (cut i.castSucc) h).card
      else if cut i.castSucc≤w i then tax i+5 else 0)≤toll i) :
    (∑i∈during a b,(rowHits T w i (cut i.castSucc) h).length)≤(32*C+1)*
      (4*(T.toKeyList.filter (inRange (cut a) h)).length+∑i∈during a b,toll i) := by
  have one:=actual_min_block primitive T w bst has cut h tax a b ab stable idle near
  have two:=sparse_proper_far_visits w bst has unique cut a b ab bounds valid idle stable (by
    intro i im lo hi
    obtain ⟨move,m,pre,post,_⟩:=near i im lo hi
    exact ⟨move,m,pre,post⟩)
  apply combine (during a b) _ (fun i=>decide (h<w i)) (fun i=>decide (cut i.castSucc≤w i)) tax toll
    (fun i=>7*positive T w i (cut i.castSucc) h+(localReceipts T w i (cut i.castSucc) h).card)
  · simpa using one
  · simpa using two
  · simpa using bill

theorem sparse_max_block {n C l N : Nat} (primitive : Summable C) (T : BinaryTree Nat) (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (unique : Function.Injective w) (bound : ∀k∈T,k≤N)
    (cut : Fin (n+1)→Nat) (tax toll : Fin n→Nat) (lN:l≤N) (cutN:∀i,cut i≤N)
    (a b : Fin (n+1)) (ab:a≤b) (bounds : ∀i∈during a b,l≤cut i.castSucc)
    (valid : ∀i∈during a b,w i<l→∀y∈rowHits T w i l (cut i.castSucc),InComponent w i y)
    (idle : ∀i∈during a b,cut i.castSucc<w i→ rowHits T w i l (cut i.castSucc)=[])
    (stable : ∀i∈during a b,(w i<l ∨ cut i.castSucc<w i)→cut i.succ=cut i.castSucc)
    (near : ∀i∈during a b,l≤w i→w i≤cut i.castSucc→cut i.succ=w i-1 ∧ 0<w i ∧
      ∃m:NearMatch,m.before=clip (N-w i) (N-l) (invT N (splaySeq T w i.castSucc)) ∧
        m.after=clip (N-w i+1) (N-l) (invT N (splaySeq T w i.succ)) ∧ m.sourceName=N-w i ∧ m.singles≤tax i)
    (bill : ∀i∈during a b,(if w i<l then 7*positive T w i l (cut i.castSucc)+(localReceipts T w i l (cut i.castSucc)).card
      else if w i≤cut i.castSucc then tax i+5 else 0)≤toll i) :
    (∑i∈during a b,(rowHits T w i l (cut i.castSucc)).length)≤(32*C+1)*
      (4*(T.toKeyList.filter (inRange l (cut a))).length+∑i∈during a b,toll i) := by
  have one:=actual_max_block primitive T w bst has bound cut l tax lN cutN a b ab stable idle near
  have two:=sparse_proper_left_visits N w bst has unique bound lN cut a b ab bounds valid idle stable (by
    intro i im lo hi
    obtain ⟨move,pos,m,pre,post,_⟩:=near i im lo hi
    exact ⟨move,pos,m,pre,post⟩)
  apply combine (during a b) _ (fun i=>decide (w i<l)) (fun i=>decide (w i≤cut i.castSucc)) tax toll
    (fun i=>7*positive T w i l (cut i.castSucc)+(localReceipts T w i l (cut i.castSucc)).card)
  · simpa using one
  · simpa using two
  · simpa using bill

#print axioms sparse_min_block
#print axioms sparse_max_block
end
end SplayLaminar.ArmWord
