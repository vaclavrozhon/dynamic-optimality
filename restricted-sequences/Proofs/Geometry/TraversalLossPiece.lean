import Geometry.TraversalLossCone
import Geometry.TraversalLossSchedule
import SplayLaminar.RetainedSubtreeWindow
import SplayLaminar.RetainedTop

/-! A genuine two-tip contact in a connected piece of the request tree.
Only the request ordering is shared with other BST algorithms. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical
open SplayTraversal.Fringe Finset
noncomputable section
variable {n : Nat} (A : DequeTraversal.Trace n) {H : Execution}

theorem bracket_in_piece (S : A.StaticSchedule H) {T U : BinaryTree Nat}
    (ambient : WholeSubtree T H.input) (piece : Retained.Top U T)
    {g d k entry : Fin H.dates} {a y b : Nat}
    (gm : H.word g ∈ U) (dm : H.word d ∈ U) (late : max g d < k) (before : k < entry)
    (left : A.Hit g.val a) (right : A.Hit d.val b) (seek : A.Hit k.val y)
    (aD : a ∈ (H.row entry.val).tree) (bD : b ∈ (H.row entry.val).tree)
    (ay : a < y) (yb : y < b) :
    ∃ i : Fin H.dates, min g d ≤ i ∧ i ≤ max g d ∧ H.word i ∈ U ∧ A.Hit i.val y := by
  let D := (H.row entry.val).tree
  have region : WholeSubtree D H.input := request_branch (H.row_mem entry.isLt)
  have source (j : Fin H.dates) : H.word j ∈ H.input := request_in (H.row_mem j.isLt)
  have cone {z : Nat} (zm : z∈H.input) (az : a≤z) (zb : z≤b) : z∈D :=
    whole_convex H.inputBST region aD bD zm az zb
  have yD : y∈D := cone ((request_branch (H.row_mem k.isLt)).key_mem (S.subtree seek)) ay.le yb.le
  have outside (u : Nat) (_ : max g.val d.val < u) (uk : u ≤ k.val) (_ : A.Hit u y) :
      A.src u < a ∨ b < A.src u := by
    let j : Fin H.dates := ⟨u,by have := k.isLt; omega⟩
    change A.src j.val < a ∨ b < A.src j.val
    rw [S.source j]
    by_contra! bad
    have je : j < entry := (show j ≤ k from uk).trans_lt before
    exact (H.after je entry.isLt).1 (cone (source j) bad.1 bad.2)
  obtain ⟨u,lo,hi,hit⟩ := A.virgin_two_dates left right ay yb late seek outside
  let i : Fin H.dates := ⟨u,by change max g.val d.val < k.val at late; have := k.isLt; omega⟩
  have lower : min g d ≤ i := lo
  have upper : i ≤ max g d := hi
  let last := max g d
  have lastMem : H.word last ∈ U := by
    rcases le_total g d with gd|dg
    · simpa only [last,max_eq_right gd] using dm
    · simpa only [last,max_eq_left dg] using gm
  have holds {j : Fin H.dates} {z : Nat} (je : j < entry) (touch : A.Hit j.val z)
      (zm : z∈D) : WholeSubtree D (H.row j.val).tree :=
    (H.after je entry.isLt).2 z (S.subtree touch) zm
  have yLast : y∈(H.row last.val).tree := by
    rcases le_total g d with gd|dg
    · have de : d<entry := (le_max_right g d).trans_lt (late.trans before)
      simpa [last,max_eq_right gd] using (holds de right bD).key_mem yD
    · have ge : g<entry := (le_max_left g d).trans_lt (late.trans before)
      simpa [last,max_eq_left dg] using (holds ge left aD).key_mem yD
  have child : H.word last∈(H.row i.val).tree := by
    rcases upper.eq_or_lt with eq|lt
    · change i=last at eq
      rw [eq]; exact request_key _
    · exact ((H.after lt last.isLt).2 y (S.subtree hit) yLast).key_mem (request_key _)
  obtain ⟨p,q,_,extent⟩ := H.subtree_window ambient
  have ga := during_mem.1 ((extent g).2 (piece.retains gm))
  have da := during_mem.1 ((extent d).2 (piece.retains dm))
  have inT : H.word i∈T := (extent i).1 (during_mem.2 ⟨by
    change min g.val d.val ≤ i.val at lower; omega,by
    change i.val ≤ max g.val d.val at upper; omega⟩)
  have native := piece.closed (subtree_bst H.inputBST ambient) (H.row i.val)
    ((H.subtree_row_mem ambient i).2 inT) _ lastMem child
  exact ⟨i,lower,upper,native,hit⟩

/-- Two contacts from one earlier date seal every intervening rank until
the first request to the containing subtree. -/
theorem sealed_before_entry (S : A.StaticSchedule H) {g k entry : Fin H.dates} {a y b : Nat}
    (earlier : g<k) (before : k<entry) (left : A.Hit g.val a) (right : A.Hit g.val b)
    (aD : a∈(H.row entry.val).tree) (bD : b∈(H.row entry.val).tree)
    (ay : a<y) (yb : y<b) : ¬A.Hit k.val y := by
  apply A.virgin_one_date left right ay yb earlier
  intro u _ uk _
  let j : Fin H.dates := ⟨u,by have := k.isLt; omega⟩
  change A.src j.val < a ∨ b < A.src j.val
  rw [S.source j]
  by_contra! bad
  have je : j<entry := (show j≤k from uk).trans_lt before
  have D := request_branch (H.row_mem entry.isLt)
  exact (H.after je entry.isLt).1 (whole_convex H.inputBST D aD bD
    (request_in (H.row_mem j.isLt)) bad.1 bad.2)

end
end DequeTraversal.Trace
