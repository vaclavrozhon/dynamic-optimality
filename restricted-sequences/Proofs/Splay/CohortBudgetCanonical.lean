import Splay.CohortBudgetActual
import Splay.CohortAges

/-! The census and all size, chronology, and endpoint fields are constructed
from the literal Splay execution. The terminal inequality is stated directly
on the total length of the actual per-pop lists. -/
namespace DequeSplay.Trace
open CohortBudget

noncomputable def cohortFamily (H : Trace) : H.ReleaseFamily :=
  Cohort.familyOfRounds H (fun p _=>Cohort.release_round_count H p)

noncomputable def cohortAccount (H : Trace) := H.cohortFamily.account

@[simp] theorem account_input (H : Trace) : H.cohortAccount.input=2*H.n := rfl

@[simp] theorem account_work (H : Trace) : H.cohortAccount.work=H.cost := H.rawPairs_length

@[simp] theorem account_columns (H : Trace) : H.cohortAccount.columns=H.ownerColumns := rfl

@[simp] theorem account_releases (H : Trace) :
    H.cohortAccount.releases=(List.range H.n).map (Cohort.release H) := rfl

@[simp] theorem account_height (H : Trace) : H.cohortAccount.height=rank H.activity := rfl

@[simp] theorem account_raw (H : Trace) : H.cohortAccount.raw=H.rawPairs := rfl

theorem cohort_raw_small : Small (fun H : Trace=>H.cohortAccount.nonGrowth)
    (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input) :=
  ReleaseFamily.raw_small cohortFamily

/-- Exact terminal adapter. Its two remaining inputs are exclusively statements
about already constructed chronological releases on the physical run. -/
theorem actual_linear_of_covers (B : Nat)
    (covers : ∀ H : Trace, H.cohortAccount.TraceCovers B)
    (descents : Small (fun H : Trace=>H.cohortAccount.activeDescents)
      (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input)) :
    ∃ c, ∀H : Trace, H.cost≤c*H.n := by
  obtain ⟨c,h⟩:=linear_of_trace_covers cohortAccount B covers cohort_raw_small descents
  refine ⟨2*c,fun H=>?_⟩
  have row:=h H
  rw [account_work,account_input] at row
  exact row.trans_eq (by ring)

end DequeSplay.Trace
