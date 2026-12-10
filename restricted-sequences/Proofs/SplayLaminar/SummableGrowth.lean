import SplayLaminar.ArmWord
import Splay.SummableLag
import Splay.RelaxedNonGrowth

/-! All comparisons use the actual finite-width trace with constants
uniform in that width. Positive rows alone contribute singleton defects. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget
open DequeSplay.Relaxed.Trace.Summable
noncomputable section
variable {q : Nat}

theorem range_invoice (f : Nat→Nat) (n : Nat) :
    ((List.range n).map f).sum=∑i∈Finset.range n,f i := by
  simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n:=n))).symm

theorem paid_volume (H : Relaxed.Trace q) : volume H ≤ H.n+2*H.cost+actualMeter H := by
  have row (t : Nat) : paidRowsize H t ≤ 1+2*(H.pairs t).length+meter (H.atTime t) (H.pairs t) := by
    by_cases empty : H.pairs t=[]
    · simp [paidRowsize,meter,empty]
    · simp only [paidRowsize,meter,empty,↓reduceIte]
      omega
  have bound:=Finset.sum_le_sum (s:=Finset.range H.n) (fun t _=>row t)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,
    Nat.nsmul_eq_mul,Nat.mul_one] at bound
  unfold actualMeter Relaxed.Trace.cost
  rw [range_invoice,range_invoice]
  exact bound

theorem nongrowth_all (b : Nat) :
    ∃C : Nat,∀q,∀H : Relaxed.Trace q,b*bill H.rawPairs (nongrowth (rank H.activity)) ≤
      H.cost+C*(H.n+actualMeter H) := by
  classical
  let d:=2000004*(b+1)
  let k:=d*d
  let c:=1+2*DequeSplay.Trace.ReceiptRows.rectCoeff k
  refine ⟨b*(1+2*c)+1,?_⟩
  intro q H
  let big:=H.nonGrowReceipts.filter (fun e=>¬e.trueLag<k)
  have sub : big ⊆ long H d := by
    intro e em
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt (Finset.mem_filter.mp em).2⟩
  have bound:=(Nat.mul_le_mul_left d (Finset.card_le_card sub)).trans
    (lag_tail H d (show 0<d by dsimp [d];omega))
  have paid:=bound.trans (Nat.mul_le_mul_left _ (paid_volume H))
  have longBudget : b*big.card≤H.cost+H.n+actualMeter H := by
    dsimp [d] at paid
    nlinarith only [paid,Nat.zero_le H.n,Nat.zero_le (actualMeter H),Nat.zero_le big.card]
  have split : (H.shortMarks k).card+big.card=H.nonGrowReceipts.card := Finset.card_filter_add_card_filter_not _
  have shortBudget := Relaxed.Trace.Encounter.short_count H k
  change (H.shortMarks k).card≤c*(2*H.n) at shortBudget
  have boundAll := H.raw_nongrowth_le
  have all:=Nat.mul_le_mul_left b (show bill H.rawPairs (nongrowth (rank H.activity))≤
      H.n+(H.shortMarks k).card+big.card by omega)
  have small:=Nat.mul_le_mul_left b shortBudget
  nlinarith only [all,longBudget,small,Nat.zero_le (b*actualMeter H),Nat.zero_le (b*c*actualMeter H)]

#print axioms paid_volume
#print axioms nongrowth_all
end
end SplayLaminar.ArmWord
