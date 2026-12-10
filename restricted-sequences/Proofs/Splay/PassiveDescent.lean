import Splay.PassiveAge
import Splay.PassiveWindow
import Splay.RelaxedCohortObservedBill
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
noncomputable section
open Classical
variable {H : Trace κ}
namespace ActiveRow
theorem paid_row_payment (a : ActiveRow H) (h : Nat→Nat) (valid : a.donor<H.n)
    (pop : H.op a.donor=.pop a.donor) (date : a.date∈(track H a.donor valid pop).paidDates) :
    bill (adj a.members) (drop (capped h a.donor)) ≤
    (∑ o∈(paidObs H).filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date),price h o) := by
  have nodup:= a.receipts_targets_nodup.of_map _
  rw [a.bill_real,bill,←List.sum_toFinset _ nodup]
  apply Finset.sum_le_sum_of_subset
  intro o here
  obtain ⟨donor,row⟩:=a.receipt_fields (List.mem_toFinset.mp here)
  apply Finset.mem_filter.mpr ⟨?_,donor,row⟩
  apply (paidObs_mem _).mpr
  have eq {p} (ow : o.left.donor=p) (v : p<H.n) (e : H.op p=.pop p)
      (actual : o.row∈(track H p v e).paidDates) :
      o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).paidDates := by
    subst p; exact actual
  exact eq donor valid pop (row ▸ date)

end ActiveRow
open ActiveRow
def paidDonorPool (H : Trace κ) (p : Nat) := (paidObs H).filter (fun o=>o.left.donor=p)

private theorem partition_bound {X : Type*} [DecidableEq X] (E : Finset X) (D : Finset Nat)
    (classify : X→Nat) (fee : X→Nat) :
    (∑ t∈D, ∑x∈E.filter (fun x=>classify x=t),fee x) ≤ ∑x∈E,fee x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun x _=>by by_cases m : classify x∈D <;> simp [Finset.sum_ite_eq,m])

theorem paid_one_donor_descents (H : Trace κ) (h : Nat→Nat) (p : Nat) :
    (paidRelease H p).descents h ≤ (∑o∈paidDonorPool H p,price h o) := by
  by_cases active : p<H.n ∧ H.op p=.pop p
  · let F:=track H p active.1 active.2
    let priceAt (t : Nat):=∑o∈(paidDonorPool H p).filter (fun o=>o.row=t),price h o
    let raw (t : Nat):= bill (adj (F.members t)) (drop (capped h p))
    have per (t) (m : t∈F.paidDates) : raw t≤priceAt t := by
      obtain ⟨valid,start,_,⟨step,_⟩,_⟩:=F.mem_dates.mp (F.paid_mem.mp m).1
      obtain ⟨pre,post,path⟩:=(F.date_path (F.paid_mem.mp m).1).1
      let row:=ActiveRow.ofFollow F (by omega : p<t) valid step pre post path
      have fine:=row.paid_row_payment h active.1 active.2 m
      change raw t≤(∑o∈(paidObs H).filter (fun o=>o.left.donor=p ∧ o.row=t),price h o) at fine
      simpa only [priceAt,paidDonorPool,Finset.filter_filter] using fine
    have parts : bill F.paidDates priceAt≤∑o∈paidDonorPool H p,price h o := by
      have nodup : F.paidDates.Nodup:=((List.nodup_range (n:=H.n)).filter _).filter _
      rw [bill,←List.sum_toFinset priceAt nodup]
      exact partition_bound _ _ _ _
    have sums:=bill_mono (xs:=F.paidDates) per
    have cons : (paidRelease H p).descents h=bill F.paidDates raw := by
      simp only [paidRelease,dite_eq_left active,paidReleaseOf,Release.descents,bill,List.map_map]
      rfl
    rw [cons]
    exact sums.trans parts
  · simp [paidRelease,active,Release.descents,bill,Release.roundFee]

theorem paid_descents (H : Trace κ) (h : Nat→Nat) :
    bill ((List.range H.n).map (paidRelease H)) (Release.descents h) ≤
      ∑o∈paidObs H,price h o := by
  simp only [bill_map]
  have part:=bill_mono (xs:=List.range H.n) (fun p _=>paid_one_donor_descents H h p)
  apply part.trans
  rw [bill,←List.sum_toFinset _ (List.nodup_range (n:=H.n))]
  exact partition_bound _ _ _ _

end
end DequeSplay.Relaxed.Cohort
