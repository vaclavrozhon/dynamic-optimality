import SplayLaminar.SummableUnit
import SplayLaminar.SummableNegative
import Splay.SummableDense

/-! In a literal relaxed one-arm trace, the total number of paired edges
is linear in the duration and the singleton positions in nonempty rows.
Initial and terminal forests here are the empty forests of an actual trace.
The constant is absolute and in particular independent of the allowed
maximum arity. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget
noncomputable section

theorem summable : ∃C : ℕ,Summable C := by
  obtain ⟨A,ext⟩:=external_units 16
  obtain ⟨B,fail⟩:=fail_of_partition ext (fun _ H=>
    Relaxed.Trace.Summable.dense_partition H 64 64 (by decide) (by decide))
  obtain ⟨D,neg⟩:=negative_physical
  exact ⟨24+B+D,total_of_column_bounds fail neg⟩

theorem all_matching_widths : ∃C : ℕ,∀q,∀H : Relaxed.Trace q,
    H.cost≤C*(H.n+actualMeter H) := summable

#print axioms summable
#print axioms all_matching_widths
end
end SplayLaminar.ArmWord
