import SplayLaminar.MixedExecution
import SplayLaminar.GeometricLayout

/-! Index translation from the actual scheduled traversal to ordinary
root-left-right order. The rank, full input subtree and ownership at a
translated row agree identically. Comparison of dates is preserved when
their input subtrees meet. No comparison of disjoint input subtrees is
needed in the daughter-selection proof. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder BinaryTree SplayOrdinary
noncomputable section
variable (H:SplayLaminar.Mixed.Execution)

def originalDate (i:Fin H.dates) : Fin H.toExecution.dates :=
  ⟨Retained.Geometric.keyDate H.toExecution (H.word i),
    (Retained.Geometric.date_spec H.toExecution (request_in (H.row_mem i.isLt))).1⟩

theorem original_request (i:Fin H.dates) :
    H.toExecution.row (H.originalDate i).val=H.row i.val :=
  H.toExecution.request_unique (H.toExecution.row_mem (H.originalDate i).isLt) (H.row_mem i.isLt)
    (Retained.Geometric.date_spec H.toExecution (request_in (H.row_mem i.isLt))).2

theorem original_word (i:Fin H.dates) : H.toExecution.word (H.originalDate i)=H.word i :=
  congrArg Request.key (H.original_request i)

theorem original_injective : Function.Injective H.originalDate := by
  intro i j eq
  apply H.word_injective
  rw [←H.original_word i,eq,H.original_word j]

theorem original_order {i j:Fin H.dates} {y} (yi:y∈(H.row i.val).tree)
    (yj:y∈(H.row j.val).tree) : H.originalDate i<H.originalDate j ↔ i<j := by
  have forward {a b:Fin H.dates} (ay:y∈(H.row a.val).tree) (by_:y∈(H.row b.val).tree)
      (ab:a<b) : H.originalDate a<H.originalDate b := by
    apply lt_of_not_ge
    intro rev
    rcases rev.eq_or_lt with eq|lt
    · exact (ne_of_lt ab) (H.original_injective eq.symm)
    · have stopped:=(H.toExecution.after lt (H.originalDate a).isLt).1
      rw [H.original_request b,H.original_request a] at stopped
      exact stopped (((H.after ab b.isLt).2 y ay by_).key_mem (request_key _))
  refine ⟨fun dates=>?_,forward yi yj⟩
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt
  · exact (lt_irrefl _ dates).elim
  · exact (lt_asymm dates (forward yj yi gt)).elim

theorem original_order_le {i j:Fin H.dates} {y} (yi:y∈(H.row i.val).tree)
    (yj:y∈(H.row j.val).tree) : H.originalDate i≤H.originalDate j ↔ i≤j :=
  le_iff_le_iff_lt_iff_lt.2 (H.original_order yj yi)

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.original_order
