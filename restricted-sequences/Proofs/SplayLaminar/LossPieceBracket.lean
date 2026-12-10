import SplayLaminar.LossRecontact
import SplayLaminar.RetainedSubtreeWindow
import SplayLaminar.RetainedTop
import SplayTraversal.LossBracket

/-! The winning bracket belongs to the same literal connected issuing
piece as the two bracket rows, even across intervening other-piece dates. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
noncomputable section
variable (H:Execution)

def Won (i:Fin H.dates) (y:Nat):Prop := y∈(H.atDate i.val).hits ∧ ¬H.Lost i y

theorem bracket_in_piece {T U:BinaryTree Nat} (ambient:WholeSubtree T H.input)
    (piece:Retained.Top U T) {g d k entry:Fin H.dates} {a y b:Nat}
    (gm:H.word g∈U) (dm:H.word d∈U) (late:max g d < k) (before:k < entry)
    (left:a∈(H.atDate g.val).hits) (right:b∈(H.atDate d.val).hits) (seek:y∈(H.atDate k.val).hits)
    (aD:a∈(H.row entry.val).tree) (bD:b∈(H.row entry.val).tree)
    (ay:a < y) (yb:y < b) :
    ∃i:Fin H.dates,min g d ≤ i ∧ i ≤ max g d ∧ H.word i∈U ∧ H.Won i y := by
  let D:=(H.row entry.val).tree
  have region:WholeSubtree D H.input:=request_branch (H.row_mem entry.isLt)
  have actual {j:Fin H.dates} {x} : x∈(H.atDate j.val).hits ↔ x∈visited (splaySeq H.initial H.word j.castSucc) (H.word j):=by
    change x∈visited (H.atDate j.val).state (H.word j) ↔ _
    rw [H.state_agrees]
  have source (j:Fin H.dates):H.word j∈H.input:=request_in (H.row_mem j.isLt)
  have cone {v:Nat} (vm:v∈H.input) (av:a ≤ v) (vb:v ≤ b) : v∈D:=
    whole_convex H.inputBST region aD bD vm av vb
  have yD:=cone (H.on_input k.isLt seek) ay.le yb.le
  have virgin {j:Fin H.dates} (je:j<entry) (z:Nat) (zm:z∈D) : ¬H.old j.val z:=by
    rintro ⟨s,sj,eq⟩
    exact (H.after (sj.trans je) entry.isLt).1 (eq ▸ zm)
  have holds {j:Fin H.dates} {z:Nat} (je:j<entry) (touch:z∈(H.atDate j.val).hits)
      (zm:z∈D) : WholeSubtree D (H.row j.val).tree:=
    (H.after je entry.isLt).2 z ((H.fresh_iff j.isLt touch).1 (virgin je _ zm)) zm
  have external (j:Fin H.dates) (_:max g d<j) (jk:j ≤ k)
      (_:y∈visited (splaySeq H.initial H.word j.castSucc) (H.word j)) :
      H.word j<a ∨ b<H.word j:=by
    by_contra no
    push Not at no
    exact (H.after (jk.trans_lt before) entry.isLt).1 (cone (source j) no.1 no.2)
  obtain ⟨i,lower,upper,hit,win⟩:=Transfer.loss_bracket H.initial H.word H.initialBST
    (fun j=>(H.same _).2 (source j)) ay yb (actual.1 left) (actual.1 right)
    late (actual.1 seek) external
  have hit_:y∈(H.atDate i.val).hits:=actual.2 hit
  have winner:H.Won i y:=by
    refine ⟨hit_,?_⟩
    change y∉Date.losses (descend (H.atDate i.val).state (H.word i)).2
    rwa [H.state_agrees]
  let last:=max g d
  have lastMem : H.word last∈U:=by rcases le_total g d with gd|dg <;> simp_all [last,max_eq_left,max_eq_right]
  have gEarly:g<entry:=(le_max_left g d).trans_lt (late.trans before)
  have dEarly:d<entry:=(le_max_right g d).trans_lt (late.trans before)
  have yLast:y∈(H.row last.val).tree:=by
    rcases le_total g d with gd|dg
    · simpa [last,max_eq_right gd] using (holds dEarly right bD).key_mem yD
    · simpa [last,max_eq_left dg] using (holds gEarly left aD).key_mem yD
  have yI:y∈(H.row i.val).tree:=(H.fresh_iff i.isLt hit_).1 (virgin (upper.trans_lt (late.trans before)) _ yD)
  have child:H.word last∈(H.row i.val).tree:=by
    rcases upper.eq_or_lt with eq|lt
    · change i=last at eq
      subst i;exact request_key _
    · exact ((H.after lt last.isLt).2 y yI yLast).key_mem (request_key _)
  obtain ⟨p,q,_,extent⟩:=H.subtree_window ambient
  have ga:=(during_mem.1 ((extent g).2 (piece.retains gm)))
  have da:=(during_mem.1 ((extent d).2 (piece.retains dm)))
  have inT:H.word i∈T:=(extent i).1 (during_mem.2 ⟨by
    change min g.val d.val ≤ i.val at lower;omega,by
    change i.val ≤ max g.val d.val at upper;omega⟩)
  have native:=piece.closed (subtree_bst H.inputBST ambient) (H.row i.val)
    ((H.subtree_row_mem ambient i).2 inT) _ lastMem child
  exact ⟨i,lower,upper,native,winner⟩

end
end SplayLaminar.Preorder.Execution
#print axioms SplayLaminar.Preorder.Execution.bracket_in_piece
