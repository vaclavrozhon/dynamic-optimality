import SplaySplit.PerturbedAtomCenter

/-! A retained interval bill can be evaluated on one literal ancestor
branch. This weighted identity preserves multiplicities and actual row
states; it is stronger than a mere inclusion of touched key sets. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayLaminar.Preorder
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem filter_weight (xs : List Row) (p : Row → Bool) (weight : Row → Nat) :
    ((xs.filter p).map weight).sum =
      (xs.map (fun row => if p row then weight row else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    by_cases yes : p row = true <;> simp [yes, ih]

namespace CompletePlan

theorem containing_retained {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    {center : Nat} (kept : center ∈ R) {row : Row} (member : row ∈ plan.rows)
    (live : center ∈ row.tree) : row.source ∈ R := by
  rw [←plan.entries_rows] at member
  obtain ⟨entry, em, eq⟩ := List.mem_map.1 member
  subst row
  rw [(plan.entry_agrees em).2]
  exact closed entry.1 (plan.entry_request em) center kept ((plan.entry_support em).1 live)

/-- We may discard all other retained rows for a weight supported on the
components containing the retained center. This gives an equality of bills. -/
theorem retained_spine_sum {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    {center : Nat} (kept : center ∈ R) (has : center ∈ T) (weight : Row → Nat)
    (supported : ∀ row ∈ plan.rows, row.source ∈ R → 0 < weight row → center ∈ row.tree) :
    (((plan.rows.filter (fun row => decide (row.source ∈ R))).map weight).sum) =
      ((plan.spineRows center).map weight).sum + weight ⟨plan.terminal center, center,plan.terminalPacking center⟩ := by
  have equal :
      ((plan.rows.filter (fun row => decide (row.source ∈ R))).map weight).sum =
        ((plan.rows.filter (fun row => decide (center ∈ row.tree))).map weight).sum := by
    rw [filter_weight plan.rows (fun row => decide (row.source ∈ R)) weight,
      filter_weight plan.rows (fun row => decide (center ∈ row.tree)) weight]
    simp only [decide_eq_true_eq]
    congr 1
    apply List.map_congr_left
    intro row member
    by_cases zero : weight row = 0
    · simp only [zero, ite_self]
    · by_cases retain : row.source ∈ R
      · have yes := supported row member retain (Nat.pos_of_ne_zero zero)
        simp only [ite_eq_left retain, ite_eq_left yes]
      · have no : center ∉ row.tree := fun live =>
          retain (plan.containing_retained bst closed kept member live)
        simp only [ite_eq_right retain, ite_eq_right no]
  rw [plan.live_rows bst has] at equal
  simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] using equal

theorem spine_sources_retained {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {R : Finset Nat} (closed : (plan.skeleton bst).Closed R)
    {center : Nat} (kept : center ∈ R) (has : center ∈ T)
    {row : Row} (member : row ∈ plan.spineRows center) : row.source ∈ R := by
  have inLive : row ∈ plan.rows.filter (fun row => decide (center ∈ row.tree)) := by
    rw [plan.live_rows bst has]
    exact List.mem_append_left _ member
  obtain ⟨inAll, live⟩ := List.mem_filter.1 inLive
  exact plan.containing_retained bst closed kept inAll (of_decide_eq_true live)

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.retained_spine_sum
#print axioms SplaySplit.Perturbed.CompletePlan.spine_sources_retained
