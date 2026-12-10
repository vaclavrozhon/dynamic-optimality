import Splay.SummableSites
import Splay.SummableStored

/-! Absolute two-case bound on finite sets of genuine shortened physical
cohort observations. It applies at every variable matching width. -/
namespace DequeSplay.Relaxed.Trace.ShortObservation
open Finset Classical
variable {κ : Nat} {H : Trace κ}
noncomputable section

theorem successes (G : Finset H.ShortObservation) (A : Finset Nat) (k K q : Nat)
    (pK : 0<K) (lag : ∀o∈G,o.right.trueLag<k) (young : ∀o∈G,o.age<k)
    (gaps : ∀o∈G,o.buffer.length≤q)
    (oldHigh : ∀o∈G,o.right.donor∈A) (middleHigh : ∀o∈G,o.left.target∈A)
    (low : ∀o∈G,(H.farTimes o.right.target).length≤K) :
    G.card≤bufferedGroupCoefficient*(k+1)^3*(q+2)^2*K*A.card := by
  classical
  apply buffered_group G A k K q pK ShortObservation.left ShortObservation.right ShortObservation.buffered
    ShortObservation.age (fun o _=>o.sameDonor) (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    lag young gaps oldHigh middleHigh low
  · intro o _ v _ r age
    exact o.right_row_unique v (congrArg Receipt.target r)
      (o.age_row_unique v (o.sameDonor.trans ((congrArg Receipt.donor r).trans v.sameDonor.symm)) age)
  · intro o _ v _ l age
    exact o.left_row_unique v (congrArg Receipt.target l)
      (o.age_row_unique v (congrArg Receipt.donor l) age)
  · exact fun o _ J h=>o.stored_visits_le J h

#print axioms successes
end
end DequeSplay.Relaxed.Trace.ShortObservation
