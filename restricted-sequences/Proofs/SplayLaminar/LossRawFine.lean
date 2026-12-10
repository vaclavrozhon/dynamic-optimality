import SplayLaminar.GeometricCost
import SplayLaminar.GeometricDaughterTime

/-! A single real visit at the date and color of its own connected issuing piece. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Execution Finset
noncomputable section
variable (H:Execution)

def finePorts (p:Piece) : Finset (Nat×Nat) :=
  (datesOf H p.top).biUnion (fun t=>((H.freshNames t).image (color (keys p.top))).image (fun c=>(t,c)))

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
    (i.val,color (keys (owner H.input ((layout H).owner i)).top) y)∈portUnion H (all H.input) := by
  let p:=owner H.input (H.word i)
  have own:Owns H.input p (H.word i):=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  have rep:=rep_named H own.1
  change owner H.input ((layout H).owner i)=p at rep
  rw [rep]
  apply in_portUnion H (p:=p) own.1
  unfold finePorts
  have date : i.val∈datesOf H p.top := by
    change i.val∈(range H.dates).filter (fun t=>(H.row t).key∈keys p.top)
    exact mem_filter.2 ⟨mem_range.2 i.isLt,keys_mem.2 own.2⟩
  apply mem_biUnion.2 ⟨i.val,date,?_⟩
  exact mem_image_of_mem _ (mem_image_of_mem _ ym)

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.physical_port
