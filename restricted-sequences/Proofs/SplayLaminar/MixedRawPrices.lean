import SplayLaminar.MixedRawBrackets
import SplayLaminar.MixedRawFine
import SplayLaminar.LossImageBill

/-! Every grouped issuing row gives one real fine color. Each receiving label
determines the outgoing daughter once the issuing piece is specified. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (request_in color)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all Owns owner_spec owner_eq typed)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H:Execution}

def fineBill (s:H.RawLoss) := ((s.donor.val,issuingColor s),leftReturn s)
def signedPorts (H:Execution) := portUnion H (all H.input) ×ˢ (univ:Finset Bool)
theorem paid_port (s:H.RawLoss) : fineBill s∈signedPorts H :=
  mem_product.2 ⟨physical_port H s.name_at_donor,mem_univ _⟩
theorem signedPorts_card (H:Execution) : (signedPorts H).card≤2*((all H.input).map (fine H)).sum := by
  unfold signedPorts
  rw [card_product]
  rw [show (univ : Finset Bool).card=2 by decide,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (portUnion_card H _)

theorem external_rows (H:Execution) :
    ((extSites H).image (fun s=>(rawGroup s,s.donor.val))).card≤2*((all H.input).map (fine H)).sum := by
  apply le_trans _ (signedPorts_card H)
  apply SplayLossRuns.image_bill (extSites H) _ fineBill _ (fun i _=>paid_port i)
  intro s sm t tm bill
  have D : s.donor=t.donor:=Fin.ext (congrArg (fun v:(Nat×Nat)×Bool=>v.1.1) bill)
  have A:=congrArg (layout H).owner D
  have palette:=congrArg (fun v:(Nat×Nat)×Bool=>v.1.2) bill
  change issuingColor s=issuingColor t at palette
  have eqC:= (branch_color H s.donor t.donor A s.name_at_donor t.name_at_donor
    (branch_cross H s (external_of_mem sm).1).1 (branch_cross H t (external_of_mem tm).1).1).1
    (by simpa only [issuingColor,roster,A] using palette)
  exact Prod.ext (Prod.ext A (Prod.ext eqC (congrArg (fun z:(Nat×Nat)×Bool=>z.2) bill))) (congrArg Fin.val D)

def markPool (H:Execution) := (range (levels H)).biUnion (layout H).marks

theorem paid_mark {s:H.RawLoss} (sm:s∈extSites H) : (roster s,receiving s)∈markPool H := by
  let P := layout H
  have real:=project_mark sm
  exact mem_biUnion.2 ⟨P.level (receiving s),mem_range.2 (within_levels H real.2.1),
    P.mem_marks.2 ⟨real,rfl⟩⟩

theorem external_columns (H:Execution) :
    ((extSites H).image (fun s=>(rawGroup s,receiving s))).card≤
      2*(∑j∈range (levels H),((layout H).marks j).card) := by
  let price:=fun s:H.RawLoss=>((roster s,receiving s),leftReturn s)
  have bill:=SplayLossRuns.image_bill (extSites H) (fun s=>(rawGroup s,receiving s)) price
    (markPool H×ˢ(univ:Finset Bool)) (fun s sm=>mem_product.2 ⟨paid_mark sm,mem_univ _⟩) (by
      intro s sm t tm eq
      have E:=external_of_mem sm
      have F:=external_of_mem tm
      have same:=congrArg (fun x:(Nat×Nat)×Bool=>x.1.1) eq
      have dest:=congrArg (fun x:(Nat×Nat)×Bool=>x.1.2) eq
      have C:=destination_branch_unique H s t E.1 F.1 E.2 F.2 same dest
      exact Prod.ext (Prod.ext same (Prod.ext C (congrArg (fun z:(Nat×Nat)×Bool=>z.2) eq))) dest)
  rw [card_product,show (univ : Finset Bool).card=2 by decide,Nat.mul_comm] at bill
  exact bill.trans (Nat.mul_le_mul_left _ card_biUnion_le)

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.external_columns
