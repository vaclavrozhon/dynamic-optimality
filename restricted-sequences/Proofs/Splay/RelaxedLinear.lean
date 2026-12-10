import Splay.RelaxedAccountActual
import Splay.RelaxedSigned
import Splay.RelaxedAllExits
import Splay.RelaxedCohortYoungCover

/-! For each fixed number of singleton positions allowed on a near removal,
all actual matched pairs have linear total cost in the number of operations.
The positions and their number may be chosen anew at every removal. -/
namespace DequeSplay.Relaxed.Trace

theorem bounded_matching_linear (κ : Nat) : ∃C:Nat,∀H:Trace κ,H.cost≤C*H.n := by
  apply linear_of_defect_covers (κ+4) _ (encounter_active_small (κ:=κ))
  intro H
  constructor
  · exact Cohort.physical_all H (κ+4) le_rfl
  · intro a
    obtain ⟨young,rest,cov,cur,sis,size⟩ := Cohort.young_covered H a
    refine ⟨young,rest,cov,cur,sis,?_⟩
    simpa only [account_work,account_input] using size

#print axioms bounded_matching_linear
end DequeSplay.Relaxed.Trace
