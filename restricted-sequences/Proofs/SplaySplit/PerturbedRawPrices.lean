import SplaySplit.PerturbedRawFine

/-! Receiving labels in the raw calendar are actual parent-table marks.
The issuing piece and receiving daughter determine the outgoing daughter,
leaving only the two possible receiving signs in the bill. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
namespace RawCalendar
variable {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)

def markPool := (range (plan.parentLevels bst)).biUnion (plan.calendar bst).marks

theorem paid_mark {s : LossSite plan.rows.get} (member : s ∈ extSites plan bst) :
    (roster plan bst s, receiving plan bst s) ∈ markPool plan bst := by
  have real := project_mark plan bst member
  exact mem_biUnion.2 ⟨(plan.calendar bst).level (receiving plan bst s),
    mem_range.2 (within_levels (plan.skeleton bst) real.2.1),
    (plan.calendar bst).mem_marks.2 ⟨real, rfl⟩⟩

theorem destination_unique (s t : LossSite plan.rows.get)
    (se : External plan bst s) (te : External plan bst t)
    (same : roster plan bst s = roster plan bst t)
    (label : receiving plan bst s = receiving plan bst t) :
    outgoing plan bst s = outgoing plan bst t := by
  exact destination_branch_unique_of_rows (plan.skeleton bst) s.contact.lt t.contact.lt
    (donor_member plan bst s) (receiver_member plan bst s)
    (donor_member plan bst t) (receiver_member plan bst t)
    se.1 te.1 se.2 te.2 same label

theorem external_columns :
    ((extSites plan bst).image (fun s => (rawGroup plan bst s, receiving plan bst s))).card ≤
      2 * plan.parentTableSize bst := by
  let price := fun s : LossSite plan.rows.get =>
    ((roster plan bst s, receiving plan bst s), leftReturn plan s)
  have bill := SplayLossRuns.image_bill (extSites plan bst)
    (fun s => (rawGroup plan bst s, receiving plan bst s)) price
    (markPool plan bst ×ˢ (univ : Finset Bool))
    (fun s member => mem_product.2 ⟨paid_mark plan bst member, mem_univ _⟩) (by
      intro s sm t tm same
      have own := congrArg (fun port : (Nat × Nat) × Bool => port.1.1) same
      have dest := congrArg (fun port : (Nat × Nat) × Bool => port.1.2) same
      change roster plan bst s = roster plan bst t at own
      change receiving plan bst s = receiving plan bst t at dest
      have daughter := destination_unique plan bst s t
        (external_of_mem plan bst sm) (external_of_mem plan bst tm) own dest
      exact Prod.ext (Prod.ext own (Prod.ext daughter
        (congrArg (fun port : (Nat × Nat) × Bool => port.2) same))) dest)
  rw [card_product, show (univ : Finset Bool).card = 2 by decide, Nat.mul_comm] at bill
  exact bill.trans (Nat.mul_le_mul_left 2 card_biUnion_le)

end RawCalendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.RawCalendar.destination_unique
#print axioms SplaySplit.Perturbed.RawCalendar.external_columns
