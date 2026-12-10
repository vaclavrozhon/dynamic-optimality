import SplayLaminar.GeometricPhysical

/-! Pure query-tree chronology: donors in distinct connected pieces,
both ancestors of one future query subtree, follow their piece-entry
order. No search path or ordinary-access physical state is used. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section

theorem query_donor_order (H : Execution) {i j entry : Fin H.dates}
    (earlier : (layout H).cut ((layout H).owner i) < (layout H).cut ((layout H).owner j))
    (left : WholeSubtree (H.row entry.val).tree (H.row i.val).tree)
    (right : WholeSubtree (H.row entry.val).tree (H.row j.val).tree) : i < j := by
  let P := layout H
  have geo := trees H
  by_contra no
  rcases lt_or_eq_of_le (le_of_not_gt no) with reversed | same
  · have ar := geo.owner_mem i
    let e : Fin H.dates := ⟨P.cut (P.owner i), geo.entry ar⟩
    obtain ⟨T, U, ambient, part, owns⟩ := geo.piece ar
    have we := (owns e).1 (geo.at_entry ar)
    have wi := (owns i).1 rfl
    have start := geo.start j
    have between : P.cut (P.owner i) ≤ j.val := earlier.le.trans start
    obtain ⟨lo, hi, _, when⟩ := H.subtree_window ambient
    have begin := during_mem.1 ((when e).2 (part.retains we))
    have finish := during_mem.1 ((when i).2 (part.retains wi))
    have sourceIn : H.word j ∈ T := (when j).1 (during_mem.2
      ⟨begin.1.trans between, (show j.val < i.val from reversed).trans finish.2⟩)
    have commonLeft := left.key_mem (request_key _)
    have commonRight := right.key_mem (request_key _)
    have down := (H.after reversed i.isLt).2 _ commonRight commonLeft
    have sourceRetained := part.closed (subtree_ordered ambient H.inputBST) (H.row j.val)
      ((H.subtree_row_mem ambient j).2 sourceIn) _ wi (down.key_mem (request_key _))
    have sameOwner := (owns j).2 sourceRetained
    exact earlier.ne (congrArg P.cut sameOwner.symm)
  · have sameOwner := congrArg P.owner same
    exact earlier.ne (congrArg P.cut sameOwner.symm)

end
end SplaySplit
#print axioms SplaySplit.query_donor_order
