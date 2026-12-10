import SplayLaminar.SparseLossBrackets
import SplayLaminar.SparseLossRawPorts
import SplayLaminar.SparseLossProjected
import SplayLaminar.GeometricDestination
import SplayLaminar.LossImageBill

namespace SplayLaminar.Preorder.PartialExecution.RawLoss
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder.Retained Geometric
open SplayLaminar.Preorder.PartialExecution.Retained
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E:PartialExecution}

private theorem port_value (pos:0<E.dates) (s:E.RawLoss) :
    portColor E pos s.donor s.name=s.issuingColor := by
  have m:Geometric.owner E.input (E.word s.donor)∈all E.input:=
    (Geometric.owner_spec E.inputBST (request_in (E.skeleton.row_mem s.donor.isLt))).1
  have eq:=rep_named E.skeleton m
  change Geometric.owner E.input s.roster=Geometric.owner E.input (E.word s.donor) at eq
  change color (keys (Geometric.owner E.input (E.word s.donor)).top) (E.project pos s.name)=
    color (keys (Geometric.owner E.input s.roster).top) (E.project pos s.name)
  rw [eq]

theorem external_rows (E:PartialExecution) (pos:0<E.dates) :
    (E.extSites.image (fun s=>(s.rawGroup,s.donor.val))).card≤2*((all E.input).map (projectedFine E pos)).sum := by
  let fee (s:E.RawLoss) : (Σ _:Fin E.dates,Nat) × Bool :=
    (⟨s.donor,portColor E pos s.donor s.name⟩,s.leftReturn)
  have card:=SplayLossRuns.image_bill E.extSites (fun s=>(s.rawGroup,s.donor.val)) fee
    (ports E pos ×ˢ (univ:Finset Bool)) (fun s _=>mem_product.2 ⟨in_ports E pos s,mem_univ _⟩) (by
      intro s sm t tm b
      have D:s.donor=t.donor:=congrArg (fun z:((Σ _:Fin E.dates,Nat)×Bool)=>z.1.1) b
      have A:=congrArg (layout E.skeleton).owner D
      have palette:=congrArg (fun z:((Σ _:Fin E.dates,Nat)×Bool)=>z.1.2) b
      change portColor E pos s.donor s.name=portColor E pos t.donor t.name at palette
      rw [port_value pos,port_value pos] at palette
      have eqC:=(branch_color_of_member E.skeleton s.donor t.donor A s.project_at_donor t.project_at_donor
        (donor_cross (external_of_mem sm).1).1 (donor_cross (external_of_mem tm).1).1).1
        (by
          change color (keys (Geometric.owner E.input s.roster).top) s.projected =
            color (keys (Geometric.owner E.input s.roster).top) t.projected
          change s.roster=t.roster at A
          change color (keys (Geometric.owner E.input s.roster).top) s.projected =
            color (keys (Geometric.owner E.input t.roster).top) t.projected at palette
          rw [←A] at palette
          exact palette)
      exact Prod.ext (Prod.ext A (Prod.ext eqC (congrArg (fun z:((Σ _:Fin E.dates,Nat)×Bool)=>z.2) b))) (congrArg Fin.val D))
  simpa only [card_product,card_univ,Fintype.card_bool,ports_card,Nat.mul_comm] using card

theorem project_mark {s:E.RawLoss} (pos:0<E.dates) (sm:s∈E.extSites) :
    E.ProjectedMark pos s.roster s.receiving := by
  have ex:=external_of_mem sm
  have rr:=receiving_daughter ex
  have cr:=donor_cross ex.1
  refine ⟨(trees E.skeleton).owner_mem s.donor,rr.1,.inr
    ⟨⟨s.donor,s.receipt,s.name,s.next,s.lost,s.active_at_receipt,rfl,rr.2.2.1,?_,?_⟩⟩⟩
  · rw [rr.2.1];exact cr.2.2.2.1
  · rw [rr.2.1];exact cr.2.2.2.2

theorem external_columns (E:PartialExecution) (pos:0<E.dates) :
    (E.extSites.image (fun s=>(s.rawGroup,s.receiving))).card≤
      2*(∑j∈range (levels E.skeleton),(E.projectionMarks pos j).card) := by
  let price:=fun s:E.RawLoss=>((s.roster,s.receiving),s.leftReturn)
  let pool:=(range (levels E.skeleton)).biUnion (E.projectionMarks pos)
  have paid {s:E.RawLoss} (sm:s∈E.extSites) : (s.roster,s.receiving)∈pool := by
    have real:=project_mark pos sm
    exact mem_biUnion.2 ⟨_,mem_range.2 (within_levels E.skeleton real.2.1),
      (E.mem_projectionMarks pos).2 ⟨real,rfl⟩⟩
  have bill:=SplayLossRuns.image_bill E.extSites (fun s=>(s.rawGroup,s.receiving)) price
    (pool×ˢ(univ:Finset Bool)) (fun s sm=>mem_product.2 ⟨paid sm,mem_univ _⟩) (by
      intro s sm t tm eq
      have L:=external_of_mem sm
      have R:=external_of_mem tm
      have same:=congrArg (fun x:(Nat×Nat)×Bool=>x.1.1) eq
      have dest:=congrArg (fun x:(Nat×Nat)×Bool=>x.1.2) eq
      have C:=destination_branch_unique_of_rows E.skeleton s.next.lt t.next.lt
        s.project_at_donor s.project_at_receipt t.project_at_donor t.project_at_receipt
        L.1 R.1 L.2 R.2 same dest
      exact Prod.ext (Prod.ext same (Prod.ext C (congrArg (fun z:((Nat×Nat)×Bool)=>z.2) eq))) dest)
  rw [card_product,show (univ:Finset Bool).card=2 by decide,Nat.mul_comm] at bill
  exact bill.trans (Nat.mul_le_mul_left _ card_biUnion_le)

end
end SplayLaminar.Preorder.PartialExecution.RawLoss
#print axioms SplayLaminar.Preorder.PartialExecution.RawLoss.external_columns
