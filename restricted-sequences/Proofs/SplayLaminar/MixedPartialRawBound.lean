import SplayLaminar.MixedPartialPrices
import SplayLaminar.MixedPartialRawSplit
import SplayLaminar.MixedPartialRawLocal

namespace SplayLaminar.Mixed.PartialExecution
open SplayLaminar.Preorder.Retained.Geometric (all)
open SplayLaminar.Mixed.Geometric (levels)
open Finset
noncomputable section
theorem raw_bound (E:PartialExecution) (pos:0<E.dates) (q:Nat) (qp:0<q) :
    q*(∑j:Fin E.dates,(E.lossReceipts j).card) ≤ q*E.footprint.card+
      7*q*((all E.input).map (projectedFine E pos)).sum+
      4*(q*q)*(∑j∈range (levels E.skeleton),(E.projectionMarks pos j).card)+E.visits := by
  have ext:=RawLoss.external_estimate E pos q qp
  have rows:=Nat.mul_le_mul_left (2*q) (RawLoss.external_rows E pos)
  have cols:=Nat.mul_le_mul_left (2*(q*q)) (RawLoss.external_columns E pos)
  have census:=Nat.mul_le_mul_left q (Retained.raw_partition E)
  have loc:=Nat.mul_le_mul_left q (Retained.local_card E pos)
  have ret:=Nat.mul_le_mul_left q (Retained.retained_card E)
  nlinarith only [ext,rows,cols,census,loc,ret]

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.raw_bound
