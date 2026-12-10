import SplayLaminar.HarmonicFarPrice
import SplayLaminar.HarmonicCapRow
import SplayLaminar.CappedSpan

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.RightCompiler Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def combined (h : Nat) (v : Nat→Nat) : Nat :=
  ∑d∈range (h+1),dyadic h d*v (2^d)

theorem combined_weak (h:Nat) {u v : Nat→Nat} (leq : ∀K,u K≤v K) :
    combined h u≤combined h v := sum_le_sum (fun d _=>Nat.mul_le_mul_left _ (leq (2^d)))

theorem combined_charge (h:Nat) {u v q : Nat→Nat} {add:Nat} (one:∀K,q K + u K ≤ v K + add) :
    combined h q + combined h u ≤ combined h v + 2*2^h*add := by
  have sum:=sum_le_sum (s:=range (h+1)) (fun d _=>Nat.mul_le_mul_left (dyadic h d) (one (2^d)))
  simp only [Nat.mul_add,sum_add_distrib,←Finset.sum_mul] at sum
  have weights:=Nat.mul_le_mul_right add (dyadic_sum h).le
  exact sum.trans (Nat.add_le_add_left weights _)

def harmonicReserve {n:Nat} (f:Nat→Nat) (C:Finset Nat) (h:Nat) (T:BinaryTree Nat) (w:Fin n→Nat)
    (i:Fin (n+1)) (lo hi:Nat) : Nat := 12*combined h (fun K=>reserve f C K T w i lo hi)

theorem harmonic_initial {n:Nat} (f:Nat→Nat) (C:Finset Nat) (h:Nat) (T:BinaryTree Nat) (w:Fin n→Nat)
    (i:Fin (n+1)) (lo hi:Nat) : harmonicReserve f C h T w i lo hi ≤ 36*2^h*((h+1)*C.card) := by
  have daily (d:Nat) (dm:d∈range (h+1)) :
      dyadic h d*reserve f C (2^d) T w i lo hi ≤ 3*C.card*2^h := by
    have start_:=Nat.mul_le_mul_left (dyadic h d) (reserve_start f C (2^d) T w i lo hi)
    have weighted : dyadic h d*2^d=2^h := by
      unfold dyadic
      rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.1 dm))]
    calc
      _ ≤ _ := start_
      _ = 3*C.card*(dyadic h d*2^d) := by ring
      _ = _ := by rw [weighted]
  have all_:=Nat.mul_le_mul_left 12 (sum_le_sum (s:=range (h+1)) daily)
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at all_
  calc harmonicReserve f C h T w i lo hi ≤ _ := all_
       _ = _ := by ring

theorem harmonic_far_row (f:Nat→Nat) (mono:Monotone f) (C:Finset Nat) (h:Nat)
    {n lo hi:Nat} {T:BinaryTree Nat} (w:Fin n→Nat) (bst:T.IsBST)
    (has:∀i,w i∈T) (distinct:Function.Injective w) (bounds:lo≤hi) (i:Fin n)
    (right:hi<w i) (active:∀y∈rowHits T w i lo hi,InComponent w i y)
    (cover:∀y∈rowHits T w i lo hi,f y∈C) :
    2^h*(colors f (rowHits T w i lo hi)).card+harmonicReserve f C h T w i.succ lo hi ≤
      harmonicReserve f C h T w i.castSucc lo hi+
      (2^h*(124*positive T w i lo hi+24*(localReceipts T w i lo hi).card)+2*(rowHits T w i lo hi).length) := by
  obtain ⟨m,bf,af,tape,eq⟩:=genuine_tape_right (splaySeq T w i.castSucc) (seq_bst bst _ _)
    (seq_member (has i) _ _) right bounds
  change contacts m=rowHits T w i lo hi at eq
  have mark (K:Nat) : payments f K m+reserve f C K T w i.succ lo hi ≤
      reserve f C K T w i.castSucc lo hi+(5*positive T w i lo hi+(localReceipts T w i lo hi).card) := by
    simpa only [payments,Nat.add_assoc] using marked_far_row f C K w bst has distinct bounds i right active cover m bf af tape eq
  have phys := combined_charge h mark
  have ord : m.before.Ordered := bf ▸ clip_order _ _ _ (seq_bst bst _ _)
  have counted:=harmonic_price f mono m ord h
  rw [eq] at counted
  change 2^h*(colors f (rowHits T w i lo hi)).card ≤ 4*(2^h*positive T w i lo hi)+2*(rowHits T w i lo hi).length+
      12*combined h (fun K=>payments f K m) at counted
  unfold harmonicReserve
  nlinarith only [counted,phys]

theorem harmonic_own {n hi lo:Nat} {T:BinaryTree Nat} (w:Fin n→Nat) (bst:T.IsBST) (has:∀i,w i∈T)
    (f:Nat→Nat) (C:Finset Nat) (h:Nat) (i:Fin n) (lx:lo≤w i) (xh:w i≤hi) (m:DequeSplay.Relaxed.NearMatch)
    (pre:m.before=clip (w i) hi (splaySeq T w i.castSucc)) (post:m.after=clip (w i+1) hi (splaySeq T w i.succ)) :
    harmonicReserve f C h T w i.succ (w i+1) hi ≤ harmonicReserve f C h T w i.castSucc lo hi+120*2^h := by
  have raw (K:Nat) : 0+reserve f C K T w i.succ (w i+1) hi ≤ reserve f C K T w i.castSucc lo hi+5 := by
    simpa using own f C K w bst has i lx xh m pre post
  have bill:=combined_charge (q:=fun _=>0) h raw
  have null:combined h (fun _=>0)=0:=by simp [combined]
  rw [null,zero_add] at bill
  unfold harmonicReserve
  nlinarith only [bill]

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.harmonic_far_row
