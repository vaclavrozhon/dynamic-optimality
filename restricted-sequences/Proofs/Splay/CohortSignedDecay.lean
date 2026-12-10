import Splay.CohortBudgetCanonical
import Splay.CohortObservedSum
import Splay.AllAgeCharged
import Splay.AllAgeAccount

/-! The signed local variation and the terminal endpoint are measured on
the same literal, globally constructed active rows. -/
namespace DequeSplay.Trace
open CohortBudget SplayAllAge
open ResidentObservation

theorem cohort_signed_endpoint (H : Trace) :
    H.cohortAccount.activeDescents ≤ signedPool H + H.cohortAccount.endpoints := by
  classical
  have paid := Cohort.genuine_descents H H.cohortAccount.height
  have pool : Cohort.ActiveRow.eligible H = nonterminalPool H := by
    ext o
    constructor
    · intro m; exact Finset.mem_filter.mpr ⟨H.mem_observationPool _,(Finset.mem_filter.mp m).2⟩
    · intro m; exact Finset.mem_filter.mpr ⟨H.mem_observationPool _,(Finset.mem_filter.mp m).2⟩
  rw [pool] at paid
  rw [signedPool_eq_capped]
  change bill ((List.range H.n).map (Cohort.release H)) (Release.descents H.cohortAccount.height)
    ≤ (∑o∈nonterminalPool H,Cohort.ActiveRow.price H.cohortAccount.height o)+
      bill ((List.range H.n).map (Cohort.release H)) (Release.roundFee H.cohortAccount.height)
  exact paid

theorem cohort_active_of_subrun (C : Nat)
    (subrun : ∀ (H : Trace) (Z : Finset (DropSite H)) (e : H.Receipt),
        (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    Small (fun H : Trace=>H.cohortAccount.activeDescents)
      (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input) := by
  apply active_small cohortAccount signedPool windowCoefficient (momentCoefficient C) 1
  · intro H
    simpa using H.cohort_signed_endpoint
  · intro b bp H
    have fee := charged_pool_bound H b C bp (subrun H)
    rw [account_input,account_work]
    exact fee.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (show H.n≤2*H.n by omega))
      (Nat.mul_le_mul_left _ (by omega)))

end DequeSplay.Trace
