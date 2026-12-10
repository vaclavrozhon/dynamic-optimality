import SplayLaminar.SparseLossPrices
import SplayLaminar.SparseLossVolume
import SplayLaminar.SparseLossRawSplit
import SplayLaminar.SparseLossRawLocal
import SplayLaminar.SparseLossLevel

/-! Sparse ordinary traversal. The size of the original dictionary enters
through the union of the original search paths of the actual requests. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder.Retained Geometric
noncomputable section
attribute [local irreducible] Retained.scale

theorem raw_bound (E:PartialExecution) (pos:0<E.dates) (q:Nat) (qp:0<q) :
    q*(∑j:Fin E.dates,(E.lossReceipts j).card) ≤ q*E.support.card+
      7*q*((all E.input).map (Retained.projectedFine E pos)).sum+
      4*(q*q)*(∑j∈range (levels E.skeleton),(E.projectionMarks pos j).card)+E.visits := by
  have ext:=RawLoss.external_estimate E pos q qp
  have rows:=Nat.mul_le_mul_left (2*q) (RawLoss.external_rows E pos)
  have cols:=Nat.mul_le_mul_left (2*(q*q)) (RawLoss.external_columns E pos)
  have census:=Nat.mul_le_mul_left q (Retained.raw_partition E)
  have loc:=Nat.mul_le_mul_left q (Retained.local_card E pos)
  have ret:=Nat.mul_le_mul_left q (Retained.retained_card E)
  nlinarith only [ext,rows,cols,census,loc,ret]

private theorem absorb (k m T L F J S:Nat)
    (v:T≤16*k+33*m+4*L)
    (loss:16*L≤16*k+7*16*F+4*(16*16)*J+T)
    (fine:128*F≤(2062*S)*m+T)
    (marks:4096*J≤2*4096*(1+4096)*m+2*T) :
    T≤(1000000000+2062*S)*(k+m) := by
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
  omega

/-- Abstract numerical parameter keeps the large physical tariff out of empty-word arithmetic. -/
private theorem lift_uniform (S:Nat) (fine:∀(E:PartialExecution) (pos:0<E.dates),
    128*((all E.input).map (Retained.projectedFine E pos)).sum ≤ (2062*S)*E.dates+E.visits) :
    ∃C:Nat,∀E:PartialExecution,E.visits ≤ C*(E.support.card+E.dates) := by
  refine ⟨1000000000+2062*S,fun E=>?_⟩
  by_cases pos:0<E.dates
  · exact @absorb E.support.card E.dates E.visits (∑j:Fin E.dates,(E.lossReceipts j).card)
      ((all E.input).map (Retained.projectedFine E pos)).sum
      (∑j∈range (levels E.skeleton),(E.projectionMarks pos j).card) S
      E.cost_of_loss_receipts (E.raw_bound pos 16 (by decide))
      (fine E pos) (E.projected_marks_budget pos 4096 (by decide))
  · have no:IsEmpty (Fin E.dates):=⟨fun i=>by have:=i.isLt;omega⟩
    have zero:E.visits=0:=by simp [visits]
    rw [zero];exact Nat.zero_le _

theorem sparse_linear : ∃C:Nat,∀E:PartialExecution,E.visits ≤ C*(E.support.card+E.dates) :=
  lift_uniform (Retained.scale (3*128)) (fun E pos=>Retained.projected_fine_sum E pos 128)

end
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.sparse_linear
