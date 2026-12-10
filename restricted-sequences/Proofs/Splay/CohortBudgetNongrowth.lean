import Splay.CohortBudgetPool
import Splay.ReceiptSites
import Splay.ActualLagSnapshot
import Splay.SnapshotLinear

/-! Genuine Splay receipts incur either an additive dyadic bill or at least
k units of the physical one-cut lag moment. This is uniform over all traces. -/
namespace DequeSplay
open CohortBudget ReceiptGrid
namespace Trace

noncomputable def shortMarks (H : Trace) (k : Nat) : Finset H.Receipt := by
  classical
  exact H.nonGrowReceipts.filter (fun e => e.trueLag<k)

namespace ReceiptSites
variable {H : Trace}

noncomputable def rawRows (E : Finset H.Receipt) (k : Nat)
    (short : ∀e∈E, e.trueLag<k) : H.ReceiptRows k H.n where
  entries := sortedRow E
  owner _ _ m := (sorted_mem.mp m).2
  order := sorted_order E
  activity _ e _ := H.activity_le e.target
  lag s e m := by
    classical
    let ls := (sortedRow E s).filter (fun b => decide (e.date<b.acquire ∧ b.acquire<e.acquire))
    have nodup : ls.Nodup := (sorted_unique E s).filter _
    have bounded : ls.length ≤ e.trueLag := by
      rw [← List.toFinset_card_of_nodup nodup]
      apply Finset.card_le_card_of_injOn (s:=ls.toFinset) (t:=e.lagRows) Receipt.acquire
      · intro a h
        obtain ⟨mr,num⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
        have cmp := of_decide_eq_true num
        have own := (sorted_mem.mp mr).2.trans (sorted_mem.mp m).2.symm
        obtain ⟨c,d⟩ := cmp
        exact e.lagRows_iff.mpr ⟨lt_trans a.before a.valid,c,d,a.target,own ▸ a.pair⟩
      · intro a ma b mb eq
        have u := (sorted_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp ma)).1).2
        have v := (sorted_mem.mp (List.mem_filter.mp (List.mem_toFinset.mp mb)).1).2
        exact a.equal_of_acquire b (u.trans v.symm) eq
    exact lt_of_le_of_lt bounded (short e (sorted_mem.mp m).1)

theorem rawRowNames (E : Finset H.Receipt) (s : Nat) :
    ((sortedRow E s).map Receipt.target).Nodup := by
  apply List.pairwise_map.mpr
  apply (sorted_unique E s).imp_of_mem
  intro a b ma mb neq same
  exact neq (a.same_pair b ((sorted_mem.mp ma).2.trans (sorted_mem.mp mb).2.symm) same)

theorem sorted_length (E : Finset H.Receipt) (s : Nat) :
    (sortedRow E s).length=(E.filter (fun e=>e.donor=s)).card := by
  classical
  rw [←List.toFinset_card_of_nodup (sorted_unique E s)]
  congr 1
  ext a
  simp [sorted_mem]

end ReceiptSites

theorem shortMarks_count (H : Trace) (k : Nat) :
    (H.shortMarks k).card ≤ (1+2*ReceiptRows.rectCoeff k)*(2*H.n) := by
  classical
  let E := H.shortMarks k
  have short : ∀ e∈E, e.trueLag<k := fun e m => (Finset.mem_filter.mp m).2
  let L := ReceiptSites.rawRows E k short
  have uq : ∀p<H.n, ((L.entries p).map Receipt.target).Nodup := fun p _=>ReceiptSites.rawRowNames E p
  have each (p : Nat) : (L.nonGrowingMarks p).length = (E.filter (fun e=>e.donor=p)).card := by
    have no : L.nonGrowingMarks p = L.entries p := by
      apply List.filter_eq_self.mpr
      intro e m
      obtain ⟨mem,owner⟩ := ReceiptSites.sorted_mem.mp m
      have low := (Finset.mem_filter.mp ((Finset.mem_filter.mp mem).1 : e∈H.nonGrowReceipts)).2
      simpa only [decide_eq_true_eq, ←owner] using low
    rw [no]
    exact ReceiptSites.sorted_length E p
  have partition : bill (List.range H.n) (fun p=>(E.filter (fun t=>t.donor=p)).card)=E.card := by
    let f := fun (p : Nat) => (E.filter (fun t=>t.donor=p)).card
    have rangeEq : (List.range H.n).toFinset = Finset.range H.n := by ext v; simp
    have sum := List.sum_toFinset f (List.nodup_range (n:=H.n))
    rw [rangeEq] at sum
    change ((List.range H.n).map f).sum=E.card
    rw [←sum]
    exact (Finset.card_eq_sum_card_fiberwise (f:=Receipt.donor) (s:=E) (t:=Finset.range H.n)
      (fun e _ => Finset.mem_range.mpr e.valid)).symm
  have fee := L.nonGrowing_total uq
  simp_rw [each] at fee
  rw [partition] at fee
  exact fee

theorem raw_nongrowth_small_of_cut (B : Nat)
    (tariff : ∀(H : Trace) u, u<H.n → H.cutCost u ≤ B*(H.atTime u).roots.length) :
    Small (fun H : Trace => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n := by
  classical
  intro b
  let k := (2*B+1)*(b+1)
  let C := b*(1+2*(1+2*ReceiptRows.rectCoeff k))+1
  refine ⟨C,fun H=>?_⟩
  let big := H.nonGrowReceipts.filter (fun e=>¬e.trueLag<k)
  let small := H.shortMarks k
  have split : small.card+big.card=H.nonGrowReceipts.card :=
    Finset.card_filter_add_card_filter_not _
  have lag : big.card*k ≤ (2*B)*(H.cost+H.n) := by
    have bill := Finset.card_nsmul_le_sum big Receipt.trueLag k (fun x m => by
      have n := (Finset.mem_filter.mp m).2
      omega)
    exact bill.trans (H.actual_lag_via_cut big B (tariff H))
  have long : b*big.card ≤ H.cost+H.n := by
    have bnd : (2*B+1)*b ≤ k := by dsimp [k]; nlinarith
    have v := (Nat.mul_le_mul_left big.card bnd).trans lag
    have w : (2*B+1)*(b*big.card)≤(2*B+1)*(H.cost+H.n) := by
      nlinarith only [v,Nat.zero_le H.cost,Nat.zero_le H.n]
    exact Nat.le_of_mul_le_mul_left w (by omega)
  have short := H.shortMarks_count k
  change small.card ≤ (1+2*ReceiptRows.rectCoeff k)*(2*H.n) at short
  have pool := H.raw_nongrowth_le
  have w : bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.n+small.card+big.card := by omega
  have y := Nat.mul_le_mul_left b w
  have s := Nat.mul_le_mul_left b short
  change b*bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.cost+C*H.n
  dsimp only [C]
  nlinarith only [y,s,long]

theorem raw_nongrowth_small :
    Small (fun H : Trace => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n :=
  raw_nongrowth_small_of_cut 800000 (fun H u hu=>H.cut_cost_le u (Nat.le_of_lt hu))

end Trace
end DequeSplay
