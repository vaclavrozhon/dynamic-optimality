import SplayLaminar.MixedPartialAbsorb
import SplayLaminar.MixedPartialRawBound
import SplayLaminar.MixedPartialFineLinear
import SplayLaminar.MixedSparseMarkSum

/-! The dictionary need only contain the requested keys. Its actual footprint
pays for the whole depth-first word with independently chosen child orders. -/
namespace SplayLaminar.Mixed.PartialExecution
open Finset
noncomputable section

theorem linear : ∃C : Nat, 0<C ∧ ∀ E : PartialExecution, E.visits ≤ C*E.footprint.card := by
  obtain ⟨D,cells⟩ := projected_fine_sum 112
  refine ⟨404+2048*2049+2*D,by omega,fun E => ?_⟩
  by_cases positive : 0<E.dates
  · exact absorb _ _ _ _ _ _ D E.dates_le_footprint E.cost_of_loss_receipts
      (E.raw_bound positive 16 (by decide)) (cells E positive)
      (E.projected_marks_budget positive 2048 (by decide))
  · haveI : IsEmpty (Fin E.dates) := ⟨fun i => by have := i.isLt; omega⟩
    simp [visits]

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.linear
