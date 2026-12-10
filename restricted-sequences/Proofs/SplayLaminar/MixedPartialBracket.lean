import SplayLaminar.MixedPartialReceipt
import SplayLaminar.MixedSparseAncestry
import SplayLaminar.RetainedTop

/-! A dictionary key between the two actual tips need never be requested.
The closed hull protects the entire region until the original subtree opens. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
open SplayLaminar.Preorder (request_key request_in)
noncomputable section
variable (E:PartialExecution)

theorem holds_of_hit {i j:Fin E.dates} {y} (ij:i<j) (seen:y∈E.truePath i) (active:E.Active j y) :
    WholeSubtree (E.skeleton.row j).tree (E.skeleton.row i).tree :=
  E.skeleton.ancestor_of_hull_hit E.initial E.initialBST E.contains ij seen active.1 active.2

theorem bracket_in_piece {T U:BinaryTree Nat} (ambient:WholeSubtree T E.input)
    (piece:Preorder.Retained.Top U T) {g d k entry:Fin E.dates} {a y b:Nat}
    (gm:E.word g∈U) (dm:E.word d∈U) (late:max g d < k) (before:k < entry)
    (left:a∈E.truePath g) (right:b∈E.truePath d) (seek:y∈E.truePath k)
    (aD:E.Active entry a) (bD:E.Active entry b) (ay:a<y) (yb:y<b) :
    ∃i:Fin E.dates,min g d ≤ i ∧ i ≤ max g d ∧ E.word i∈U ∧ E.Won i y := by
  let H:=E.skeleton
  have yD:E.Active entry y:=⟨aD.1.trans ay.le,yb.le.trans bD.2⟩
  have external (j:Fin E.dates) (_:max g d<j) (jk:j≤k) (_:y∈E.truePath j) :
      E.word j<a ∨ b<E.word j:=by
    by_contra missed
    push Not at missed
    have inner:=H.within_subtree entry (request_in (H.row_mem j.isLt)) (aD.1.trans missed.1) (missed.2.trans bD.2)
    exact (H.after (jk.trans_lt before) entry.isLt).1 inner
  obtain ⟨i,lower,upper,hit,win⟩:=Transfer.loss_bracket E.initial E.word E.initialBST E.present
    ay yb left right late seek external
  let last:=max g d
  have lastMem:E.word last∈U:=by rcases le_total g d with gd|dg <;> simp_all [last,max_eq_left,max_eq_right]
  have gEarly:g<entry:=(le_max_left g d).trans_lt (late.trans before)
  have dEarly:d<entry:=(le_max_right g d).trans_lt (late.trans before)
  have Qlast:E.word entry∈(H.row last.val).tree:=by
    change (E.skeleton.row entry.val).key∈(E.skeleton.row (max g d).val).tree
    rcases le_total g d with gd|dg
    · rw [max_eq_right gd]
      exact (E.holds_of_hit dEarly right bD).key_mem (request_key _)
    · rw [max_eq_left dg]
      exact (E.holds_of_hit gEarly left aD).key_mem (request_key _)
  have Qi:= (E.holds_of_hit (upper.trans_lt (late.trans before)) hit yD).key_mem (request_key _)
  have child:E.word last∈(H.row i.val).tree:=by
    rcases upper.eq_or_lt with eq|lt
    · change i=last at eq
      subst i;exact request_key _
    · exact ((H.after lt last.isLt).2 _ Qi Qlast).key_mem (request_key _)
  obtain ⟨p,q,_,extent⟩:=H.subtree_window ambient
  have ga:=during_mem.1 ((extent g).2 (piece.retains gm))
  have da:=during_mem.1 ((extent d).2 (piece.retains dm))
  have inT:E.word i∈T:=(extent i).1 (during_mem.2 ⟨by
    change min g.val d.val ≤ i.val at lower;omega,by
    change i.val ≤ max g.val d.val at upper;omega⟩)
  have native:=piece.closed (subtree_bst E.inputBST ambient) (H.row i.val)
    ((Mixed.same_requests T H.rightFirst).mem_iff.mp ((H.subtree_row_mem ambient i).2 inT)) _ lastMem child
  exact ⟨i,lower,upper,native,hit,win⟩

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.bracket_in_piece
