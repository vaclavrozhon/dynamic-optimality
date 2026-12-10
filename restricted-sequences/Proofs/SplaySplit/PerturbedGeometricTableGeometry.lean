import SplaySplit.PerturbedGeometricCalendar
import SplaySplit.PerturbedCalendarPhysical
import SplaySplit.DonorOrder

/-! Discharge every physical parent-table premise on the concrete split
calendar. Donor chronology uses only static query ancestors; the actual
winning contact is supplied by the kernel-checked split PieceBracket. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
namespace CompletePlan

theorem calendar_entry {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {u : Nat} (member : u ∈ (plan.calendar bst).roots) :
    (plan.calendar bst).cut u < plan.rows.length := by
  let H := plan.skeleton bst
  have old := (trees H).entry member
  have dates : H.dates = plan.rows.length := plan.skeleton_dates bst
  change (layout H).cut u < plan.rows.length
  omega

theorem calendar_ambient {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {u y : Nat} (member : u ∈ (plan.calendar bst).roots) (inside : y ∈ (plan.calendar bst).inside u) :
    y ∈ (plan.rows.get ⟨(plan.calendar bst).cut u, plan.calendar_entry bst member⟩).tree := by
  let H := plan.skeleton bst
  let e : Fin plan.rows.length := ⟨(plan.calendar bst).cut u, plan.calendar_entry bst member⟩
  apply (plan.support_at e y).2
  have row := plan.skeleton_row bst e
  change H.row ((plan.calendar bst).cut u) = plan.requestAt e at row
  rw [←row]
  exact (trees H).ambient member inside

theorem calendar_piece {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a : Nat} (member : a ∈ (plan.calendar bst).roots) :
    ∃ A U : Tree, WholeSubtree A plan.queryTree ∧ Top U A ∧
      ∀ i : Fin plan.rows.length, (plan.calendar bst).owner i = a ↔ (plan.rows.get i).source ∈ U := by
  let H := plan.skeleton bst
  obtain ⟨A, U, whole, top, owns⟩ := (trees H).piece member
  refine ⟨A, U, whole, top, ?_⟩
  intro i
  have actual := owns (plan.skeletonDate bst i)
  rw [plan.static_word bst i] at actual
  exact actual

theorem calendar_before_donor {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {a b u v : Nat} (um : u ∈ (plan.calendar bst).roots) (vm : v ∈ (plan.calendar bst).roots)
    (same : (plan.calendar bst).parent u = (plan.calendar bst).parent v)
    (earlier : (plan.calendar bst).cut a < (plan.calendar bst).cut b)
    (w : (plan.calendar bst).Crossing a u) (z : (plan.calendar bst).Crossing b v) :
    w.donor < z.donor := by
  let H := plan.skeleton bst
  let P := plan.calendar bst
  let D := P.parent u
  let wi := plan.skeletonDate bst w.donor
  let zi := plan.skeletonDate bst z.donor
  have nested := plan.calendar_nested bst
  have rootD : D ∈ P.roots := nested.parent_mem um
  let e : Fin H.dates := ⟨(layout H).cut D, (trees H).entry rootD⟩
  have wLive : w.target ∈ (plan.rows.get w.donor).tree :=
    visited_mem (List.mem_toFinset.1 w.next.first)
  have zLive : z.target ∈ (plan.rows.get z.donor).tree :=
    visited_mem (List.mem_toFinset.1 z.next.first)
  have wInput := plan.static_member bst w.donor wLive
  have zInput := plan.static_member bst z.donor zLive
  have wInD := nested.includes um w.member
  have zInD := nested.includes vm z.member
  rw [←same] at zInD
  have wEntry := (trees H).ambient rootD wInD
  have zEntry := (trees H).ambient rootD zInD
  have zw : zi.val < e.val := by
    change z.donor.val < P.cut (P.parent u)
    rw [same]
    exact z.before
  have aw : WholeSubtree (H.row e.val).tree (H.row wi.val).tree :=
    (H.after w.before e.isLt).2 w.target wInput wEntry
  have az : WholeSubtree (H.row e.val).tree (H.row zi.val).tree :=
    (H.after zw e.isLt).2 z.target zInput zEntry
  have order : (layout H).cut ((layout H).owner wi) < (layout H).cut ((layout H).owner zi) := by
    change P.cut (P.owner w.donor) < P.cut (P.owner z.donor)
    calc
      P.cut (P.owner w.donor) = P.cut a := congrArg P.cut w.issuer
      _ < P.cut b := earlier
      _ = P.cut (P.owner z.donor) := (congrArg P.cut z.issuer).symm
  exact query_donor_order H order aw az

theorem calendar_physical {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) :
    Calendar.Physical plan (plan.calendar bst) := by
  let H := plan.skeleton bst
  refine ⟨plan.calendar_entry bst, plan.calendar_ambient bst, (trees H).order,
    plan.calendar_piece bst, ?_⟩
  intro a b u v um vm same earlier w z
  exact plan.calendar_before_donor bst um vm same earlier w z

theorem calendar_bracket {T : Tree} (plan : CompletePlan T) (bst : T.IsBST) (j : Nat) :
    (plan.calendar bst).Bracket j :=
  Calendar.Physical.bracket plan bst (plan.calendar_physical bst) (plan.calendar_nested bst) j

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.calendar_physical
#print axioms SplaySplit.Perturbed.CompletePlan.calendar_bracket
