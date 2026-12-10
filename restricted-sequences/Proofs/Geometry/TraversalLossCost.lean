import Geometry.TraversalLossLocal
import Geometry.TraversalLossFar
import Geometry.TraversalLossLevel

/-! Transfer accounting and absorption on the original Greedy history.
The only data from the input decomposition that remain are the actual
occupied singleton and hanging cells on each row. -/
namespace DequeTraversal.Trace
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained.Geometric Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {A : Trace n} {H : Execution}

theorem loss_cost_cells (G : A.StaticSchedule H) :
    A.degreeOfDates (List.range n) ≤ 276*n + 12*(A.cells H).card := by
  let M := ∑ j ∈ range (levels H), (A.armMarks H j).card
  have cap : (univ : Finset A.Receipt) ⊆ (localReceipts G ∪ enteringNames G) ∪ remote G := by
    intro s _
    by_cases same : s.giver G = s.getter G
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,same⟩))
    · by_cases inside : s.inGetter G
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,same,inside⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,same,inside⟩)
  have total := (card_le_card cap).trans (card_union_le _ _)
  have firstTwo := card_union_le (localReceipts G) (enteringNames G)
  have localBill := localReceipts_card G
  have entryBill := enteringNames_card G
  have outside := remote_card G
  have allHits := A.contact_budget
  have levelBill := armMarks_budget G 16 (by decide)
  change 16*M ≤ _ at levelBill
  change (remote G).card ≤ 4*(A.cells H).card+4*M at outside
  simp only [card_univ,Fintype.card_coe] at total
  omega

end
end DequeTraversal.Trace
