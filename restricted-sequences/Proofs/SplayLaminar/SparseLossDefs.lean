import SplayLaminar.SparseLossReceipt

namespace SplayLaminar.Preorder.PartialExecution
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def lossReceipts (E:PartialExecution) (j:Fin E.dates) : Finset Nat :=
  (E.names j).filter (fun y=>∃i:Fin E.dates,E.Recontact i j y ∧ E.Lost i y)

end
end SplayLaminar.Preorder.PartialExecution
