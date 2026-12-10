import SplayLaminar.MixedFineDefinition
import SplayLaminar.MixedGeometricLayout
import SplayLaminar.LossBlockColors

/-! A single real visit at the date and color of its own connected issuing piece. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (request_in color)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all Owns owner_spec owner_eq typed)
noncomputable section
variable (H:Execution)

def finePorts (p:Piece) : Finset (Nat×Nat) :=
  (H.pieceRows p.top).biUnion (fun i=>(H.freshColors p.top i).image (fun c=>(i.val,c)))

theorem finePorts_card (p:Piece) : (finePorts H p).card≤fine H p := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  exact fun _ _=>card_image_le

def portUnion : List Piece → Finset (Nat×Nat)
  | []=>∅
  | p::ps=>finePorts H p ∪ portUnion ps

theorem portUnion_card (ps:List Piece) : (portUnion H ps).card≤(ps.map (fine H)).sum := by
  induction ps with
  | nil=>simp [portUnion]
  | cons p ps ih=>exact (card_union_le _ _).trans (Nat.add_le_add (finePorts_card H p) ih)

theorem in_portUnion {p:Piece} {ps:List Piece} (pm:p∈ps) {z:Nat×Nat} (zm:z∈finePorts H p) :
    z∈portUnion H ps := by
  induction ps with
  | nil=>exact (List.not_mem_nil pm).elim
  | cons x xs ih=>
    rcases List.mem_cons.1 pm with rfl|m
    · exact mem_union_left _ zm
    · exact mem_union_right _ (ih m)

set_option maxHeartbeats 1000000 in
theorem physical_port {i:Fin H.dates} {y:Nat} (ym:y∈H.freshNames i.val) :
    (i.val,color (Preorder.Retained.keys (owner H.input ((layout H).owner i)).top) y)∈portUnion H (all H.input) := by
  let p:=owner H.input (H.word i)
  have own:Owns H.input p (H.word i):=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  have rep:=rep_named H own.1
  change owner H.input ((layout H).owner i)=p at rep
  rw [rep]
  apply in_portUnion H (p:=p) own.1
  unfold finePorts
  have date : i∈H.pieceRows p.top := mem_filter.2 ⟨mem_univ _,own.2⟩
  apply mem_biUnion.2 ⟨i,date,?_⟩
  exact mem_image_of_mem _ (mem_image_of_mem _ ym)

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.physical_port
