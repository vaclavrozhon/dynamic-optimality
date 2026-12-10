import Splay.PassiveRemainder
import Splay.PassiveSisters
/-! Every actual owner step belongs either to the first matching rounds
or to the charged exceptional and surviving inventory. The early steps
carry their actual raw current and sister pairs with finite multiplicity. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget

theorem paid_young_covered {w : Nat} (H : Trace κ) (width : H.PaidWidth w) :
    ∀a:Nat,∃young rest : List OwnerStep,
      (steps H.ownerColumns).Subperm (young++rest) ∧
      (young.map OwnerStep.current).Subperm H.rawPairs ∧
      (young.map OwnerStep.sister).Subperm ((List.replicate (a+(w+2)) H.rawPairs).flatten) ∧
      rest.length≤(w+4)*(a+(w+2)+2)*(2*H.n)+H.cost/2^a := by
  classical
  intro a
  refine ⟨paidYoungSteps H w a,paidOlderSteps H w a,?_,?_,paid_young_sisters H w a,?_⟩
  · have coverage := (List.filter_append_perm (fun q=>decide (PaidYoung H w a q)) (steps H.ownerColumns)).symm
    simpa [paidYoungSteps,paidOlderSteps] using coverage.subperm
  · exact ((List.filter_sublist ..).map OwnerStep.current).subperm.trans H.current_subperm
  · have sum := paid_older_length H width a
    rw [H.account_work] at sum
    exact sum.trans (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left (w+4) (show 1+(a+(w+2))≤a+(w+2)+2 by omega))
        (show H.n≤2*H.n by omega)) _)

end DequeSplay.Relaxed.Cohort
