import SplayTraversal.FringeBills

/-! The finite account telescope also works after restricting the initial
contours to names that will really be visited in the selected time interval. -/
namespace SplayTraversal.Fringe
open DequeSplay.RightCompiler

theorem scaled_credit (K k : Nat) (pos : 0<K) :
    K*credit k≤k+K*(1+Nat.clog 2 K) := by
  by_cases zero : k=0
  · simp [credit,zero]
  · have h:=Nat.mod_add_div k K
    have rem:=Nat.mod_lt k pos
    have pre : k≤K*(1+k/K) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have pwK:=Nat.le_pow_clog (by decide : 1<2) K
    have pwq : 1+k/K ≤ 2^(k/K) := by
      have bound:=Nat.lt_two_pow_self (n:=k/K)
      omega
    have bound : k≤2^(Nat.clog 2 K+k/K) := by
      rw [pow_add]; exact pre.trans (Nat.mul_le_mul pwK pwq)
    have log:=Nat.clog_le_of_le_pow bound
    have paid:=Nat.mul_le_mul_left K (Nat.add_le_add_left log 1)
    simp only [credit,zero,↓reduceIte]
    have quot:=Nat.mul_div_le k K
    calc
      K*(1+Nat.clog 2 k) ≤ K*(1+(Nat.clog 2 K+k/K)) := paid
      _ = K*(1+Nat.clog 2 K) + K*(k/K) := by ring
      _ ≤ k+K*(1+Nat.clog 2 K) := by omega

theorem scaled_initial (K : Nat) (pos : 0<K) (sizes : List Nat) :
    K*(sizes.map credit).sum ≤ sizes.sum+K*sizes.length*(1+Nat.clog 2 K) := by
  induction sizes with
  | nil=>simp
  | cons k ks ih=>
    have one:=scaled_credit K k pos
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at *
    omega

/-- Untouched label accounts and the opposite contour can be carried as
separate credits. A gained root on the opposite contour contributes at most
one ordinary credit, or an additional one in the bad-name account. -/
structure RowLedger where
  matching : Matching
  blocks : List Account
  partition : tape matching=(blocks.map Account.word).flatten
  inactiveBefore : Nat
  inactiveAfter : Nat
  inactiveCharge : Nat
  inactive_bound : inactiveAfter ≤ inactiveBefore+inactiveCharge

namespace RowLedger

def start (r : RowLedger) := (r.blocks.map Account.old).sum+r.inactiveBefore
def finish (r : RowLedger) := (r.blocks.map Account.new).sum+r.inactiveAfter
def charge (r : RowLedger) := (r.blocks.map Account.bill).sum+r.inactiveCharge

theorem spend (r : RowLedger) :
    r.blocks.length+2*r.finish≤1+2*r.start+2*r.charge := by
  have h:=row_budget r.matching r.blocks r.partition
  have n:=r.inactive_bound
  unfold start finish charge
  omega
end RowLedger

inductive LedgerSeq : Nat→List RowLedger→Nat→Prop
  | nil (start : Nat) : LedgerSeq start [] start
  | cons {rows : List RowLedger} {last : Nat} (r : RowLedger)
      (rest : LedgerSeq r.finish rows last) : LedgerSeq r.start (r::rows) last

theorem run_spend {a b : Nat} {rows : List RowLedger} (h : LedgerSeq a rows b) :
    (rows.map (fun r=>r.blocks.length)).sum+2*b≤rows.length+2*a+2*(rows.map RowLedger.charge).sum := by
  induction h with
  | nil => simp
  | cons r _ ih=>
    have s:=r.spend
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem tuned_epoch {a b : Nat} {rows : List RowLedger} (h : LedgerSeq a rows b)
    (sizes : List Nat) (initial : a≤(sizes.map credit).sum) (K : Nat) (pos : 0<K) :
    K*(rows.map (fun r=>r.blocks.length)).sum≤
      2*sizes.sum + K*(rows.length+2*(rows.map RowLedger.charge).sum+
        2*sizes.length*(1+Nat.clog 2 K)) := by
  have spend := run_spend h
  have basis:=scaled_initial K pos sizes
  have hstart:=Nat.mul_le_mul_left K initial
  have body:=Nat.mul_le_mul_left K (show (rows.map (fun r=>r.blocks.length)).sum≤
    rows.length+2*a+2*(rows.map RowLedger.charge).sum by omega)
  ring_nf at basis body hstart ⊢
  omega

#print axioms tuned_epoch
end SplayTraversal.Fringe
