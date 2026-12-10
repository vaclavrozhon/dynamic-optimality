import SplayLaminar.SparseLossReceipt
import SplayLaminar.RetainedSubtreeWindow
import SplayLaminar.RetainedTop
import SplayTraversal.LossBracket

/-! The winning bracket belongs to the same literal connected issuing
piece as the two bracket rows, even across intervening other-piece dates. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
noncomputable section
variable (E:PartialExecution)

theorem bracket_in_piece (pos:0<E.dates) {T U:BinaryTree Nat} (ambient:WholeSubtree T E.input)
    (piece:Retained.Top U T) {g d k entry:Fin E.dates} {a y b:Nat}
    (gm:E.word g∈U) (dm:E.word d∈U) (late:max g d < k) (before:k < entry)
    (left:a∈E.truePath g) (right:b∈E.truePath d) (seek:y∈E.truePath k)
    (aD:E.project pos a∈(E.skeleton.row entry.val).tree) (bD:E.project pos b∈(E.skeleton.row entry.val).tree)
    (ay:a < y) (yb:y < b) :
    ∃i:Fin E.dates,min g d ≤ i ∧ i ≤ max g d ∧ E.word i∈U ∧ E.Won i y := by
  let D:=(E.skeleton.row entry.val).tree
  have region:WholeSubtree D E.input:=request_branch (E.skeleton.row_mem entry.isLt)
  have project_mem (v:Nat) : E.project pos v∈E.input :=
    request_in (E.skeleton.row_mem (E.owner pos v).isLt)
  have cone {v:Nat} (av:a ≤ v) (vb:v ≤ b) : E.project pos v∈D :=
    whole_convex E.inputBST region aD bD (project_mem _) (E.project_mono _ av) (E.project_mono _ vb)
  have yD:=cone ay.le yb.le
  have before_mem {j:Fin E.dates} {z:Nat} (je:j<entry) (touch:z∈E.truePath j)
      (zm:E.project pos z∈D) : E.project pos z∈(E.skeleton.row j.val).tree :=
    (E.project_cell pos j z).1 (contained_future_hits E.initialBST E.present E.skeleton.avoids231
      E.skeleton.word_injective je ((E.project_cell pos entry z).2 zm) touch)
  have holds {j:Fin E.dates} {z:Nat} (je:j<entry) (touch:z∈E.truePath j)
      (zm:E.project pos z∈D) : WholeSubtree D (E.skeleton.row j.val).tree:=
    (E.skeleton.after je entry.isLt).2 (E.project pos z) (before_mem je touch zm) zm
  have external (j:Fin E.dates) (_:max g d<j) (jk:j ≤ k)
      (_:y∈visited (splaySeq E.initial E.word j.castSucc) (E.word j)) :
      E.word j<a ∨ b<E.word j:=by
    by_contra no
    push Not at no
    have forbidden:=cone no.1 no.2
    rw [E.project_fixed pos j] at forbidden
    exact (E.skeleton.after (jk.trans_lt before) entry.isLt).1 forbidden
  obtain ⟨i,lower,upper,hit,win⟩:=Transfer.loss_bracket E.initial E.word E.initialBST
    E.present ay yb left right late seek external
  have winner:E.Won i y:=⟨hit,win⟩
  let last:=max g d
  have lastMem : E.word last∈U:=by rcases le_total g d with gd|dg <;> simp_all [last,max_eq_left,max_eq_right]
  have gEarly:g<entry:=(le_max_left g d).trans_lt (late.trans before)
  have dEarly:d<entry:=(le_max_right g d).trans_lt (late.trans before)
  have yLast:E.project pos y∈(E.skeleton.row last.val).tree:=by
    rcases le_total g d with gd|dg
    · simpa [last,max_eq_right gd] using (holds dEarly right bD).key_mem yD
    · simpa [last,max_eq_left dg] using (holds gEarly left aD).key_mem yD
  have yI:E.project pos y∈(E.skeleton.row i.val).tree:= before_mem (upper.trans_lt (late.trans before)) hit yD
  have child:E.word last∈(E.skeleton.row i.val).tree:=by
    rcases upper.eq_or_lt with eq|lt
    · change i=last at eq
      subst i;exact request_key _
    · exact ((E.skeleton.after lt last.isLt).2 (E.project pos y) yI yLast).key_mem (request_key _)
  obtain ⟨p,q,_,extent⟩:=E.skeleton.subtree_window ambient
  have ga:=(during_mem.1 ((extent g).2 (piece.retains gm)))
  have da:=(during_mem.1 ((extent d).2 (piece.retains dm)))
  have inT:E.word i∈T:=(extent i).1 (during_mem.2 ⟨by
    change min g.val d.val ≤ i.val at lower;omega,by
    change i.val ≤ max g.val d.val at upper;omega⟩)
  have native:=piece.closed (subtree_bst E.inputBST ambient) (E.skeleton.row i.val)
    ((E.skeleton.subtree_row_mem ambient i).2 inT) _ lastMem child
  exact ⟨i,lower,upper,native,winner⟩

end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.bracket_in_piece
