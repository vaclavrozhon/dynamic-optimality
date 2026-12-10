import Splay.RelaxedSignedSites
import Splay.RelaxedReceiptAge

/-! A uniformly linear age moment and distinct productive rows turn the
physical encounter tariff into an arbitrarily small work coefficient. -/
namespace DequeSplay.Relaxed.Trace
open CohortBudget SplayAllAge
namespace ResidentObservation
variable {κ : Nat}

theorem signed_price_small
    (pick : (H : Trace κ)→Finset H.ResidentObservation)
    (B : Nat)
    (prod : ∀H : Trace κ,pick H⊆Cohort.productiveObs H)
    (bounded : ∀H : Trace κ,(∑o∈pick H,(1+Cohort.productiveAge o))≤B*(H.cost+H.n)) :
    Small (fun H=>∑o∈pick H,(o.upperHeight-o.lowerHeight)) Trace.cost Trace.n := by
  let D:=3*B+200000*(κ+4)*(κ+3)
  intro k
  let b:=(D+1)*(k+1)
  have bp : 1≤b := Nat.mul_pos (by omega) (by omega)
  let F:=(encounterGoodCoefficient*(b^2+1)^3)*(6*polyConst 6)
  let pay:=b*F*2+D
  refine ⟨pay,fun H=>?_⟩
  have distinct : ∀o∈pick H,∀p∈pick H,o.right=p.right → Cohort.productiveAge o=Cohort.productiveAge p → o = p := by
    intro o ho p hp eq young
    have same:=o.sameDonor.trans ((congrArg Receipt.donor eq).trans p.sameDonor.symm)
    exact o.right_and_row_unique p eq (Cohort.age_row_unique o p (prod H ho) (prod H hp) same young)
  have fees := lag_age_combined_of_budget (pick H) Cohort.productiveAge B (bounded H) distinct
  have tariff := signed_encounter_bound (pick H) (D*(H.cost+H.n)) (prod H) fees b bp
  let X:=∑o∈pick H,(o.upperHeight-o.lowerHeight)
  change b*X≤b*F*(2*H.n)+D*(H.cost+H.n) at tariff
  change k*X≤_
  have enough : (D+1)*(k*X)≤(D+1)*(H.cost+pay*H.n) := by
    have bound : b*X≤D*H.cost+pay*H.n := by
      calc
        _ ≤ _ := tariff
        _ = _ := by dsimp only [pay]; ring
    have lb : (D+1)*(k*X)≤b*X := by
      dsimp only [b]
      exact (Nat.mul_assoc _ _ _).symm.le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have rb : D*H.cost+pay*H.n ≤ (D+1)*(H.cost+pay*H.n) := by
      nlinarith only [Nat.zero_le H.cost,Nat.zero_le (D*(pay*H.n))]
    exact lb.trans (bound.trans rb)
  exact Nat.le_of_mul_le_mul_left enough (by omega)

end ResidentObservation
end DequeSplay.Relaxed.Trace
