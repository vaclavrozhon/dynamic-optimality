import SplayLaminar.SummableTerminal
import SplayLaminar.SummableGrowth

/-! Pay rare late or sparsely matched ordinary owner changes together with
external steps and the genuine sister/target nongrowth receipts. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget
open Relaxed.Trace.Summable
noncomputable section

def externalUnits {q : ℕ} (H : Relaxed.Trace q) :=
  bill (Cohort.paidExternal H) (fun e=>1+(rank H.activity) e.old)

theorem external_le_paid {q : ℕ} (H : Relaxed.Trace q) :
    (Cohort.paidExternal H).length≤externalUnits H ∧
    externalFee H (rank H.activity)≤externalUnits H := by
  have one : bill (Cohort.paidExternal H) (fun _=>1)=(Cohort.paidExternal H).length := by simp [bill]
  have lower:=bill_mono (xs:=Cohort.paidExternal H) (fun e _ => show 1≤1+rank H.activity e.old by omega)
  have tier:=bill_mono (xs:=Cohort.paidExternal H) (fun e _=>show rank H.activity e.old≤1+rank H.activity e.old by omega)
  exact ⟨one ▸ lower,by simpa only [externalFee,externalUnits,bill_map] using tier⟩

/-- Only the 64×64 division of the true ordinary cohorts is needed for
a work coefficient of one quarter. All constants are independent of q. -/
theorem fail_of_partition {A : ℕ}
    (ext : ∀q,∀H : Relaxed.Trace q,16*(Cohort.paidExternal H).length≤H.cost+A*(H.n+actualMeter H))
    (cover : ∀q,∀H : Relaxed.Trace q,∃early rest : List OwnerStep,
      (steps H.ownerColumns).Subperm (early++rest++Cohort.paidExternal H) ∧
      (early.map OwnerStep.sister).Subperm ((List.replicate 4096 H.rawPairs).flatten) ∧
      4096*rest.length≤64*volume H+64*H.cost ∧
      (early.map OwnerStep.current).Subperm H.rawPairs) :
    ∃C : ℕ,∀q,∀H : Relaxed.Trace q,
      4*columnFailures (rank H.activity) H.ownerColumns≤H.cost+C*(H.n+actualMeter H) := by
  obtain ⟨D,ng⟩:=nongrowth_all (16*4097)
  refine ⟨D+A+1,?_⟩
  intro q H
  obtain ⟨early,rest,split,sister,bound,curr⟩:=cover q H
  have f:=young_failures (rank H.activity) 4096 H.ownerColumns H.rawPairs early (rest++Cohort.paidExternal H)
    (by simpa only [List.append_assoc] using split) curr sister
  rw [List.length_append] at f
  have raw:=ng q H
  have exterior:=ext q H
  have v:=paid_volume H
  have late : 16*rest.length≤H.cost+(H.n+actualMeter H) := by omega
  nlinarith only [f,raw,late,exterior,Nat.zero_le (D*(H.n+actualMeter H)),
    Nat.zero_le (A*(H.n+actualMeter H)),Nat.zero_le H.n,Nat.zero_le (actualMeter H)]

#print axioms fail_of_partition
end
end SplayLaminar.ArmWord
