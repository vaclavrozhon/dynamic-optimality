import Splay.PassiveWindow
import Splay.RelaxedAccountActual
namespace DequeSplay.Relaxed
structure PaidRun (q : Nat) where
  ambient : Nat
  h : Trace ambient
  width : h.PaidWidth q
namespace PaidRun
open CohortBudget
noncomputable section
open Classical
variable {q : Nat}

def account (x : PaidRun q) : DefectAccount (q+2) where
  input := 2*x.h.n
  raw := x.h.rawPairs
  columns := x.h.ownerColumns
  far := x.h.activity
  height := rank x.h.activity
  releases := (List.range x.h.n).map (Cohort.paidRelease x.h)
  power := x.h.cohortAccount.power
  population := by
    simpa only [bill_map,Cohort.paid_release_donor] using x.h.activity_budget
  childMass := by
    have same:=x.h.cohortAccount.childMass
    rw [x.h.account_releases,x.h.account_raw,bill_map] at same
    simpa only [bill_map,Cohort.paid_release_children] using same
  roundCount _ m := by
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp m
    exact Cohort.paid_release_rounds _ x.width _
  columnEnds := x.h.cohortAccount.columnEnds
  nonpersistent := x.h.cohortAccount.nonpersistent

@[simp] theorem work (x : PaidRun q) : x.account.work=x.h.cost := x.h.rawPairs_length
@[simp] theorem input (x : PaidRun q) : x.account.input=2*x.h.n := rfl
theorem paid_many_lagged {κ : Nat} (H : Trace κ) (width : H.PaidWidth q) (R : Finset H.Receipt) (k : Nat) :
    k*(R.filter (fun e=>k≤e.trueLag)).card ≤ Trace.lagCoeff q*(H.cost+H.n) := by
  classical
  let bad := R.filter (fun e=>k≤e.trueLag)
  have l : k*bad.card ≤ ∑ e∈bad,e.trueLag := by
    calc
      _ = ∑ _e∈bad,k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun e he=>(Finset.mem_filter.mp he).2)
  have v := Trace.PaidWidth.actual_lag_linear H width bad
  have base : 2*H.cost+(q+1)*H.n ≤ (q+3)*(H.cost+H.n) := by
    nlinarith only [Nat.zero_le (q*H.cost),Nat.zero_le H.cost,Nat.zero_le H.n]
  exact l.trans (v.trans (by simpa [Trace.lagCoeff,Nat.mul_assoc] using Nat.mul_le_mul_left (200000*(q+4)) base))

theorem nonGrowth_small :
    Small (fun x:PaidRun q=>x.account.nonGrowth) (fun x=>x.account.work) (fun x=>x.account.input) := by
  intro b
  let k := (Trace.lagCoeff q)*(b+1)
  refine ⟨b*(1+2*(1+2*DequeSplay.Trace.ReceiptRows.rectCoeff k))+1,fun x=>?_⟩
  let H:=x.h
  dsimp only
  rw [work,input]
  let big := H.nonGrowReceipts.filter (fun e=>¬e.trueLag<k)
  let small := H.shortMarks k
  have split : small.card+big.card=H.nonGrowReceipts.card := Finset.card_filter_add_card_filter_not _
  have l := paid_many_lagged H x.width H.nonGrowReceipts k
  have same : H.nonGrowReceipts.filter (fun e=>k≤e.trueLag)=big := by
    ext e; simp [big]
  rw [same] at l
  have long : b*big.card≤H.cost+H.n := by
    have pos : 0 < Trace.lagCoeff q := by unfold Trace.lagCoeff; positivity
    have paid : (Trace.lagCoeff q)*(b*big.card) ≤ (Trace.lagCoeff q)*(H.cost+H.n) := by
      dsimp [k] at l
      nlinarith only [l,Nat.zero_le big.card]
    exact Nat.le_of_mul_le_mul_left paid pos
  have sh := Trace.Encounter.short_count H k
  change small.card≤_ at sh
  have pool := H.raw_nongrowth_le
  have base := Nat.mul_le_mul_left b (show bill H.rawPairs (nongrowth (rank H.activity))≤H.n+small.card+big.card by omega)
  change b*bill H.rawPairs (nongrowth (rank H.activity))≤H.cost+_* (2*H.n)
  have goal : b*bill H.rawPairs (nongrowth (rank H.activity))≤H.cost+(b*(1+2*(1+2*DequeSplay.Trace.ReceiptRows.rectCoeff k))+1)*H.n := by
    nlinarith only [base,long,Nat.mul_le_mul_left b sh]
  exact goal.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
end PaidRun
end DequeSplay.Relaxed
