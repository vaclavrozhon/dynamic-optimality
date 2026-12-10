import SplayLaminar.SignedPhysical
import SplayLaminar.SummableFees
import Splay.ShortOrdinaryTotal

/-! Full true chronological weighted column variation at every row width. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget Relaxed.Trace
noncomputable section

theorem negative_physical : ∃D : ℕ,∀q,∀H : Relaxed.Trace q,
    4*columnDrops (rank H.activity) H.ownerColumns≤H.cost+D*(H.n+actualMeter H) := by
  obtain ⟨C,cap⟩:=fee_budgets 12
  obtain ⟨D,desc⟩:=signed_physical 12
  exact ⟨C+C+D,close_negative (fun _ H=>ShortObservation.ordinary_drops H _)
    (fun q H=>(cap q H).2) (fun q H=>(cap q H).1) desc⟩

#print axioms negative_physical
end
end SplayLaminar.ArmWord
