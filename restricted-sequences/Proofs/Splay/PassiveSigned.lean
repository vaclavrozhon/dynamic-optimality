import Splay.PassiveAccount
import Splay.PassiveSignedSites
import Splay.PassiveDescent
namespace DequeSplay.Relaxed.PaidRun
open CohortBudget SplayAllAge DequeSplay.Relaxed.Trace.ResidentObservation
variable {q : Nat}
noncomputable section
open Classical
theorem price_small :
    Small (fun x:PaidRun q=>∑o∈Cohort.paidObs x.h,(o.upperHeight-o.lowerHeight))
      (fun x=>x.h.cost) (fun x=>x.h.n) := by
  let B:=(q+3)^2
  let D:=3*B+200000*(q+4)*(q+3)
  intro k
  let b:=(D+1)*(k+1)
  have bp : 1≤b := Nat.mul_pos (by omega) (by omega)
  let F:=(Trace.encounterGoodCoefficient*(b^2+1)^3)*(6*polyConst 6)
  let pay:=b*F*2+D
  refine ⟨pay,fun x=>?_⟩
  let H:=x.h
  let pick := Cohort.paidObs (κ:=x.ambient)
  have fund := (Cohort.paid_age_budget H x.width).trans (Nat.mul_le_mul_left _ (Nat.le_add_right H.cost H.n))
  have distinct : ∀o∈pick H,∀p∈pick H,o.right=p.right → Cohort.paidAge o=Cohort.paidAge p → o = p := by
    intro o ho p hp eq young
    have same:=o.sameDonor.trans ((congrArg Trace.Receipt.donor eq).trans p.sameDonor.symm)
    exact o.right_and_row_unique p eq (Cohort.paid_age_unique o p ho hp same young)
  have fees := paid_combined x.width (pick H) Cohort.paidAge B fund distinct
  have tariff := paid_signed_bound (pick H) (D*(H.cost+H.n)) Finset.Subset.rfl fees b bp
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

theorem active_small : Small (fun x:PaidRun q=>x.account.activeDescents) (fun x=>x.account.work)
    (fun x=>x.account.input) := by
  intro b
  obtain ⟨C,piece⟩:=price_small (q:=q) b
  refine ⟨C,fun x=>?_⟩
  let H:=x.h
  let h:=rank H.activity
  have cover:=Cohort.paid_descents H h
  have price (o : H.ResidentObservation) : Cohort.ActiveRow.price h o=o.upperHeight-o.lowerHeight := by
    change min (h o.left.donor) (h o.left.target)-min (h o.left.donor) (h o.right.target)=
      min (h o.left.donor) (h o.left.target)-h o.right.target
    omega
  simp_rw [price] at cover
  have pre := (Nat.mul_le_mul_left b cover).trans (piece x)
  dsimp only at pre
  dsimp only
  rw [work,input]
  exact pre.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _)
end
end DequeSplay.Relaxed.PaidRun
