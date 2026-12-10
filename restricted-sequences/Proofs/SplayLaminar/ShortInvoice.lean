import SplayLaminar.SummableInvoice
import Splay.ShortObservation

/-! Height accounts for the literal shortened-list neighbors, including the
true first and last ordinary pairs on each row. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget Relaxed.Trace
open Relaxed.Trace.Summable SplayAllAge Finset
noncomputable section

def shortInputs {q : ℕ} (H : Relaxed.Trace q) : DropInputs H H.ShortObservation where
  seen := H.shortPool
  right o := o.right
  center o := o.left.target
  age o := o.age
  buffer o := o.buffer.length
  centerValid o _ := owner_target_bound o.left

/-- The two dates in an identity are taken from the actual same donor. -/
theorem short_separate {q : ℕ} {H : Relaxed.Trace q} (o p : H.ShortObservation)
    (right : o.right=p.right) (age : o.age=p.age) : o=p := by
  have same := o.sameDonor.trans ((congrArg Receipt.donor right).trans p.sameDonor.symm)
  exact o.right_row_unique p (congrArg Receipt.target right) (o.age_row_unique p same age)

theorem short_discount_small_of {C : ℕ}
    (slots : ∀q,∀H : Relaxed.Trace q,(shortInputs H).Slots C)
    (ages : ∀q,∀H : Relaxed.Trace q,(∑o∈H.shortPool,(1+o.age)) ≤ 2*volume H)
    (buffers : ∀q,∀H : Relaxed.Trace q,(∑o∈H.shortPool,o.buffer.length) ≤ volume H)
    (k : ℕ) : ∃D,∀q,∀H : Relaxed.Trace q,
      k*(shortInputs H).discount≤H.cost+D*(H.n+actualMeter H) := by
  obtain ⟨D,budget⟩:=DropInputs.small_discount 6 C k
  refine ⟨D,fun q H=>budget q H (shortInputs H) (slots q H)
    (fun o _ p _=>short_separate o p) ?_⟩
  have a := ages q H
  have b := buffers q H
  have v := paid_volume H
  change (∑o∈H.shortPool,(1+o.age))+(∑o∈H.shortPool,o.buffer.length)≤_
  omega

#print axioms short_discount_small_of
end
end SplayLaminar.ArmWord
