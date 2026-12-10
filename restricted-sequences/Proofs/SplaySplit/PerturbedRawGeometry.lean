import SplaySplit.PerturbedGeometricMarks
import SplaySplit.PerturbedGlobalCones
import SplayLaminar.GeometricDestination
import SplayLaminar.LossLabelOrder
import SplayLaminar.LossGroupSites

/-! Raw-loss geometry on actual split receipts. The old query-tree
lemmas are used only in their input-membership forms; every contact,
loss and sleeping interval below belongs to plan.rows. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
namespace RawCalendar
variable {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)

abbrev roster (s : LossSite plan.rows.get) := (plan.calendar bst).owner s.donor
abbrev destination (s : LossSite plan.rows.get) := (plan.calendar bst).owner s.receiver
abbrev outgoing (s : LossSite plan.rows.get) := branch (plan.skeleton bst) (roster plan bst s) s.target
abbrev receiving (s : LossSite plan.rows.get) := branch (plan.skeleton bst) (destination plan bst s) s.target
abbrev issuingColor (s : LossSite plan.rows.get) :=
  color (keys (owner plan.queryTree (roster plan bst s)).top) s.target
abbrev leftReturn (s : LossSite plan.rows.get) := decide ((plan.rows.get s.receiver).source < s.target)
abbrev rawGroup (s : LossSite plan.rows.get) : Nat × Nat × Bool :=
  (roster plan bst s, outgoing plan bst s, leftReturn plan s)

def External (s : LossSite plan.rows.get) : Prop :=
  roster plan bst s ≠ destination plan bst s ∧
    s.target ∉ (owner plan.queryTree (destination plan bst s)).top

def extSites := (univ : Finset (LossSite plan.rows.get)).filter (External plan bst)

theorem external_of_mem {s : LossSite plan.rows.get} (member : s ∈ extSites plan bst) :
    External plan bst s := (mem_filter.1 member).2

theorem donor_member (s : LossSite plan.rows.get) :
    s.target ∈ ((plan.skeleton bst).row (plan.skeletonDate bst s.donor).val).tree :=
  plan.static_member bst s.donor (visited_mem (List.mem_toFinset.1 s.contact.first))

theorem receiver_member (s : LossSite plan.rows.get) :
    s.target ∈ ((plan.skeleton bst).row (plan.skeletonDate bst s.receiver).val).tree :=
  plan.static_member bst s.receiver (visited_mem (List.mem_toFinset.1 s.contact.second))

theorem branch_cross (s : LossSite plan.rows.get)
    (different : roster plan bst s ≠ destination plan bst s) :
    s.target ∉ (owner plan.queryTree (roster plan bst s)).top ∧
      s.donor.val < (plan.calendar bst).cut (outgoing plan bst s) ∧
      (plan.calendar bst).cut (outgoing plan bst s) ≤ s.receiver.val ∧
      s.donor.val < (plan.calendar bst).cut (destination plan bst s) ∧
      (plan.calendar bst).cut (destination plan bst s) ≤ s.receiver.val := by
  exact branch_cross_of_rows (plan.skeleton bst) (i := plan.skeletonDate bst s.donor)
    (j := plan.skeletonDate bst s.receiver) s.contact.lt
    (donor_member plan bst s) (receiver_member plan bst s) different

abbrev IsDaughter (i : Fin plan.rows.length) (u y : Nat) :=
  u ∈ (plan.calendar bst).roots ∧
    (plan.calendar bst).parent u = (plan.calendar bst).owner i ∧
    y ∈ (plan.calendar bst).inside u ∧ i.val < (plan.calendar bst).cut u ∧
    ((∀ z ∈ (plan.calendar bst).inside u, (plan.rows.get i).source < z) ∨
      (∀ z ∈ (plan.calendar bst).inside u, z < (plan.rows.get i).source))

theorem issuing_daughter {s : LossSite plan.rows.get} (external : External plan bst s) :
    IsDaughter plan bst s.donor (outgoing plan bst s) s.target := by
  have data := (branch_spec_of_member (plan.skeleton bst) (plan.skeletonDate bst s.donor)
    (donor_member plan bst s)).resolve_left (branch_cross plan bst s external.1).1
  rw [plan.static_word bst s.donor] at data
  exact data

theorem receiving_daughter {s : LossSite plan.rows.get} (external : External plan bst s) :
    IsDaughter plan bst s.receiver (receiving plan bst s) s.target := by
  have data := (branch_spec_of_member (plan.skeleton bst) (plan.skeletonDate bst s.receiver)
    (receiver_member plan bst s)).resolve_left external.2
  rw [plan.static_word bst s.receiver] at data
  exact data

theorem crossing_entry {s : LossSite plan.rows.get} (external : External plan bst s) :
    s.donor.val < (plan.calendar bst).cut (outgoing plan bst s) ∧
      (plan.calendar bst).cut (outgoing plan bst s) ≤ s.receiver.val :=
  ⟨(branch_cross plan bst s external.1).2.1, (branch_cross plan bst s external.1).2.2.1⟩

theorem return_shore {s : LossSite plan.rows.get} (external : External plan bst s)
    {z : Nat} (member : z ∈ (plan.calendar bst).inside (receiving plan bst s)) :
    (leftReturn plan s = true → (plan.rows.get s.receiver).source < z) ∧
      (leftReturn plan s = false → z < (plan.rows.get s.receiver).source) := by
  have data := receiving_daughter plan bst external
  rcases data.2.2.2.2 with left | right
  · have yes : leftReturn plan s = true := decide_eq_true (left _ data.2.2.1)
    exact ⟨fun _ => left _ member, fun no => by simp [yes] at no⟩
  · have no : leftReturn plan s = false := decide_eq_false (not_lt_of_gt (right _ data.2.2.1))
    exact ⟨fun yes => by simp [no] at yes, fun _ => right _ member⟩

theorem equal_target {s t : LossSite plan.rows.get} (sm : s ∈ extSites plan bst)
    (tm : t ∈ extSites plan bst) (group : rawGroup plan bst s = rawGroup plan bst t)
    (target : s.target = t.target) : s = t := by
  have first := crossing_entry plan bst (external_of_mem plan bst sm)
  have second := crossing_entry plan bst (external_of_mem plan bst tm)
  have same := congrArg (fun g : Nat × Nat × Bool => g.2.1) group
  change outgoing plan bst s = outgoing plan bst t at same
  rw [←same] at second
  exact LossSite.eq_at_cut target first.1 first.2 second.1 second.2

theorem project_mark {s : LossSite plan.rows.get} (member : s ∈ extSites plan bst) :
    (plan.calendar bst).Mark (roster plan bst s) (receiving plan bst s) := by
  have external := external_of_mem plan bst member
  have daughter := receiving_daughter plan bst external
  have crossing := branch_cross plan bst s external.1
  refine ⟨(trees (plan.skeleton bst)).owner_mem (plan.skeletonDate bst s.donor),
    daughter.1, .inr ⟨⟨s, rfl, daughter.2.2.1, ?_, ?_⟩⟩⟩
  · rw [daughter.2.1]
    exact crossing.2.2.2.1
  · rw [daughter.2.1]
    exact crossing.2.2.2.2

theorem external_order : SplayLossRuns.NoGroupedAlternation (extSites plan bst)
    (rawGroup plan bst) LossSite.target (receiving plan bst) := by
  let H := plan.skeleton bst
  let P := plan.calendar bst
  apply SplayLossRuns.no_grouped_crossing (extSites plan bst) (rawGroup plan bst)
    LossSite.target (receiving plan bst) (fun s => s.donor.val) (fun s => s.receiver.val)
    (fun s => (plan.rows.get s.receiver).source) (fun g => P.cut g.2.1)
    (fun u => P.cut (P.parent u)) P.cut (fun u z => z ∈ P.inside u) (fun g => g.2.2)
  · exact fun s sm => crossing_entry plan bst (external_of_mem plan bst sm)
  · intro s sm
    have data := receiving_daughter plan bst (external_of_mem plan bst sm)
    exact ⟨data.2.1 ▸ owner_before H (plan.skeletonDate bst s.receiver), data.2.2.2.1⟩
  · exact fun s sm => (receiving_daughter plan bst (external_of_mem plan bst sm)).2.2.1
  · intro s sm t _ v vm same lower upper
    have first := receiving_daughter plan bst (external_of_mem plan bst sm)
    have last := receiving_daughter plan bst (external_of_mem plan bst vm)
    have root := by_root H first.1
    have tInput := (request_branch (H.row_mem (plan.skeletonDate bst t.receiver).isLt)).key_mem
      (receiver_member plan bst t)
    exact keys_mem.2 (whole_convex H.inputBST (typed root.1).whole
      (keys_mem.1 first.2.2.1) (keys_mem.1 (same ▸ last.2.2.1)) tInput lower.le upper.le)
  · intro s sm t tm different member
    have first := receiving_daughter plan bst (external_of_mem plan bst sm)
    have second := receiving_daughter plan bst (external_of_mem plan bst tm)
    exact nested_entries H first.1 second.1 different member second.2.2.1
  · exact fun s sm _ member => return_shore plan bst (external_of_mem plan bst sm) member
  · intro s _ t _ earlier later bounds
    exact plan.global_sleeping bst s.contact earlier later
      (by simpa only [min_comm] using bounds.1.le)
      (by simpa only [max_comm] using bounds.2.le) t.contact.second

end RawCalendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.RawCalendar.external_order
#print axioms SplaySplit.Perturbed.RawCalendar.project_mark
