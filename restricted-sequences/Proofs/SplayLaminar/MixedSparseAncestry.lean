import SplayLaminar.MixedSparseCalendar

/-! An earlier physical visit to a rank inside a later query subtree's
closed hull must be made by an ancestor. The rank may be an extra key of
the independently chosen initial dictionary. -/
namespace SplayLaminar.Mixed.Execution
open BinaryTree SplayOrdinary SplayTree SplayTraversal.Physical
open SplayLaminar.Preorder (request_branch request_in request_key)
noncomputable section
variable (H : Execution)

private theorem bound_date {i : Fin H.dates} {y : Nat} (hy : y∈(H.row i).tree) :
    ∃j : Fin H.dates, i ≤ j ∧ H.word j = y := by
  obtain ⟨j,eq⟩ := H.bound_at i hy
  have atJ : H.word j ∈ (H.row i).tree := by rw [eq]; exact hy
  exact ⟨j,le_of_not_gt (fun ji => (H.after ji i.isLt).1 atJ), eq⟩

theorem ancestor_of_hull_hit (T : BinaryTree Nat) (tb : T.IsBST) (has : ∀x∈H.input,x∈T)
    {i j : Fin H.dates} (ij : i<j) {y : Nat} (seen : y∈SplayTraversal.Physical.Mixed.path T H.word i)
    (lower : H.lo j ≤ y) (upper : y ≤ H.hi j) :
    WholeSubtree (H.row j).tree (H.row i).tree := by
  let C := H.sparseCalendar T tb has
  have low : H.lo i ≤ H.hi j := by
    apply le_of_not_gt
    intro apart
    obtain ⟨v,jv,eq⟩ := H.bound_date (H.hi_mem j)
    have sep := C.separatesLow i v (ij.trans_le jv) (show H.word v<H.lo i by omega) y seen
    omega
  have high : H.lo j ≤ H.hi i := by
    apply le_of_not_gt
    intro apart
    obtain ⟨v,jv,eq⟩ := H.bound_date (H.lo_mem j)
    have sep := C.separatesHigh i v (ij.trans_le jv) (show H.hi i<H.word v by omega) y seen
    omega
  have overlap := (H.after ij j.isLt).2
  have bi := H.owner_bounds i
  have bj := H.owner_bounds j
  by_cases starts : H.lo i ≤ H.lo j
  · have key := (request_branch (H.row_mem j.isLt)).key_mem (H.lo_mem j)
    exact overlap _ (H.within_subtree i key starts high) (H.lo_mem j)
  · have key := (request_branch (H.row_mem i.isLt)).key_mem (H.lo_mem i)
    exact overlap _ (H.lo_mem i) (H.within_subtree j key (by omega) low)

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.ancestor_of_hull_hit
