import Splay.PassiveSigned
import Splay.PassiveAllExits
import Splay.PassiveCover

/-! Empty matchings are unrestricted. Every nonempty matching may leave
at most q singleton survivors. Visits responsible for no actual pairing
make no contribution to the measured pair cost. -/
namespace DequeSplay.Relaxed.Trace
open CohortBudget

theorem passive_matching_linear (q : Nat) :
    ∃C:Nat,∀κ,∀H:Trace κ,H.PaidWidth q→H.cost≤C*H.n := by
  have cover (x : PaidRun q) : x.account.TraceCovers (q+4) := by
    constructor
    · exact Cohort.physical_paid_all x.h x.width (q+4) le_rfl
    · intro a
      obtain ⟨young,rest,cov,cur,sis,sz⟩:=Cohort.paid_young_covered x.h x.width a
      refine ⟨young,rest,cov,cur,sis,?_⟩
      rw [PaidRun.work,PaidRun.input]
      exact sz
  obtain ⟨C,cost⟩:=DefectAccount.linear PaidRun.account (q+4) cover
    PaidRun.nonGrowth_small PaidRun.active_small
  refine ⟨2*C,fun κ H w=>?_⟩
  have h:=cost (⟨κ,H,w⟩:PaidRun q)
  rw [PaidRun.work,PaidRun.input] at h
  exact h.trans_eq (by dsimp; ring)
#print axioms passive_matching_linear
end DequeSplay.Relaxed.Trace
