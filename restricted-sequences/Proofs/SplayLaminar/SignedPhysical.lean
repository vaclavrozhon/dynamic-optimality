import SplayLaminar.ShortInvoice
import Splay.SummableSuccess
import Splay.ShortAge
import Splay.ShortBuffers

/-! Genuine signed transition bill, uniformly in the number of unmatched
positions on each physical row. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget Relaxed.Trace
open SplayAllAge Finset
noncomputable section

theorem short_slots {q : ℕ} (H : Relaxed.Trace q) :
    (shortInputs H).Slots bufferedGroupCoefficient := by
  intro G _ A k K w _ pos good
  apply ShortObservation.successes G A k K w pos
  · exact fun o m=>(good o m).1
  · exact fun o m=>(good o m).2.1
  · exact fun o m=>(good o m).2.2.1
  · exact fun o m=>(good o m).2.2.2.2.1
  · exact fun o m=>(good o m).2.2.2.2.2
  · exact fun o m=>(good o m).2.2.2.1

theorem signed_physical (k : ℕ) : ∃D : ℕ,∀q,∀H : Relaxed.Trace q,
    k*(∑o∈H.shortPool,drop (capped (rank H.activity) o.left.donor)
        (o.left.target,o.right.target)) ≤ H.cost+D*(H.n+actualMeter H) := by
  obtain ⟨D,fee⟩:=short_discount_small_of (fun _ H=>short_slots H)
    (fun _ H=>ShortObservation.age_mass H) (fun _ H=>ShortObservation.buffer_mass H) k
  refine ⟨D,fun q H=>?_⟩
  have cost := fee q H
  have eq : (shortInputs H).discount =
      ∑o∈H.shortPool,drop (capped (rank H.activity) o.left.donor) (o.left.target,o.right.target) := by
    apply sum_congr rfl
    intro o _
    change min (gainHeight H.activity o.right.donor) (gainHeight H.activity o.left.target)-
      gainHeight H.activity o.right.target = min (gainHeight H.activity o.left.donor) (gainHeight H.activity o.left.target)-
      min (gainHeight H.activity o.left.donor) (gainHeight H.activity o.right.target)
    rw [←o.sameDonor]
    omega
  rw [eq] at cost
  exact cost

#print axioms signed_physical
end
end SplayLaminar.ArmWord
