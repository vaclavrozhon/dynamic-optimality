import Splay.RelaxedSignedBudget
import Splay.RelaxedCohortAgeBudget
import Splay.RelaxedAccountActual

namespace DequeSplay.Relaxed.Trace
open CohortBudget

noncomputable def productivePrice {κ} (H : Trace κ) : Nat :=
  ∑o∈Cohort.productiveObs H,(o.upperHeight-o.lowerHeight)

theorem productive_price_small {κ} : Small (productivePrice (κ:=κ)) Trace.cost Trace.n := by
  apply ResidentObservation.signed_price_small Cohort.productiveObs ((κ+3)^2) (fun _=>Finset.Subset.rfl)
  intro H
  exact (Cohort.round_age_budget H).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem encounter_active_small_of_bill {κ}
    (cover : ∀H : Trace κ, H.cohortAccount.activeDescents ≤
      ∑o∈Cohort.productiveObs H,(min (H.cohortAccount.height o.left.donor) (H.cohortAccount.height o.left.target) -
             min (H.cohortAccount.height o.left.donor) (H.cohortAccount.height o.right.target))) :
    Small (fun H : Trace κ =>H.cohortAccount.activeDescents)
      (fun H=>H.cohortAccount.work) (fun H=>H.cohortAccount.input) := by
  intro k
  obtain ⟨C,piece⟩:=productive_price_small (κ:=κ) k
  refine ⟨C, fun H=>?_⟩
  have price (o : H.ResidentObservation) :
      min (H.cohortAccount.height o.left.donor) (H.cohortAccount.height o.left.target) -
        min (H.cohortAccount.height o.left.donor) (H.cohortAccount.height o.right.target) =
        o.upperHeight-o.lowerHeight := by
    change min (ResidentObservation.height H o.left.donor) (ResidentObservation.height H o.left.target) -
      min (ResidentObservation.height H o.left.donor) (ResidentObservation.height H o.right.target) =
      min (ResidentObservation.height H o.left.donor) (ResidentObservation.height H o.left.target) -
      ResidentObservation.height H o.right.target
    omega
  have bound := cover H
  simp_rw [price] at bound
  have transfer := (Nat.mul_le_mul_left k bound).trans (piece H)
  change k*H.cohortAccount.activeDescents ≤ H.cohortAccount.work+C*H.cohortAccount.input
  rw [account_work,account_input]
  exact transfer.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _)

end DequeSplay.Relaxed.Trace
