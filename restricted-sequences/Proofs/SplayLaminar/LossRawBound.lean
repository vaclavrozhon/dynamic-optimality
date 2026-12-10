import SplayLaminar.LossRawLocal

/-! Original fresh Splay losing-frame receipts, from native physical visits all
the way to fine geometric ports and promoted marks. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Execution Finset
noncomputable section

theorem raw_bound (H:Execution) (q:Nat) (positive:0<q) :
    q*(∑j:Fin H.dates,(H.lossReceipts j).card) ≤
      q*H.dates + 6*q*((all H.input).map (fine H)).sum +
      4*(q*q)*(∑j∈range (levels H),((layout H).marks j).card) + H.rowCost H.allRows := by
  let E := extSites H
  let F := ((all H.input).map (fine H)).sum
  let J := ∑j∈range (levels H),((layout H).marks j).card
  have ext:=external_estimate H q positive
  have rows:=Nat.mul_le_mul_left (2*q) (external_rows H)
  have cols:=Nat.mul_le_mul_left (2*(q*q)) (external_columns H)
  have census:=Nat.mul_le_mul_left q (raw_partition H)
  have localFee:=Nat.mul_le_mul_left q (local_card H)
  have ownFee:=Nat.mul_le_mul_left q (retained_card H)
  nlinarith only [ext,rows,cols,census,localFee,ownFee]

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.raw_bound
