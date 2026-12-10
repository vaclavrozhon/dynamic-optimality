import SplayLaminar.MixedCenterIncidence
import SplayLaminar.GeometricCost

/-! Every distinct fresh color on a retained piece belongs to the genuine
mixed row. The static geometric partition is unchanged by sibling order. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open BinaryTree SplayOrdinary SplayTree SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:SplayLaminar.Mixed.Execution)

def fine (p:Geometric.Piece) := ∑i∈H.pieceRows p.top,(H.freshColors p.top i).card

def feeAtKey (f:Fin H.dates→Nat) (x:Nat) := ∑i:Fin H.dates,if H.word i=x then f i else 0

theorem piece_mass (f:Fin H.dates→Nat) {Q A:Tree} (bst:Q.IsBST) (top:Top A Q) :
    (∑i∈H.pieceRows A,f i) = mass (H.feeAtKey f) A := by
  rw [←key_mass _ bst top]
  unfold feeAtKey pieceRows
  rw [sum_filter,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Finset.sum_ite_eq]

theorem piece_partition (f:Fin H.dates→Nat) :
    ((Geometric.all H.input).map (fun p=>∑i∈H.pieceRows p.top,f i)).sum=∑i:Fin H.dates,f i := by
  have parts:=List.map_congr_left (l:=Geometric.all H.input)
    (f:=fun p=>∑i∈H.pieceRows p.top,f i) (g:=fun p=>mass (H.feeAtKey f) p.top)
    (fun p pm=>by
      have c:=(Geometric.parts_spec _ _ (Geometric.all_cap _) pm).1
      exact H.piece_mass f (subtree_bst H.inputBST c.whole) c.kept)
  have full:H.pieceRows H.input=univ:=by
    ext i
    simp [pieceRows,show H.word i∈H.input from request_in (H.row_mem i.isLt)]
  rw [parts,Geometric.all,Geometric.parts_mass,←H.piece_mass f H.inputBST (Top.self _),full]

theorem piece_pop :
    ((Geometric.all H.input).map (fun p=>(Retained.keys p.top).card)).sum=H.dates := by
  have parts:=List.map_congr_left (l:=Geometric.all H.input)
    (f:=fun p=>(Retained.keys p.top).card) (g:=fun p=>mass (fun _=>1) p.top)
    (fun p pm=>by
      have c:=(Geometric.parts_spec _ _ (Geometric.all_cap _) pm).1
      exact size_mass (subtree_bst H.inputBST c.whole) c.kept)
  rw [parts,Geometric.all,Geometric.parts_mass,←size_mass H.inputBST (Top.self _),H.dates_eq]
  exact (List.toFinset_card_of_nodup ((IsBST_iff_toKeyList_sorted _).1 H.inputBST).nodup).trans
    (num_nodes_eq_length_toKeyList _).symm

theorem piece_volume : (∑i:Fin H.dates,H.physicalVolume i)=H.rowCost H.allRows := by
  have eq : ∀i:Fin H.dates,H.physicalVolume i=(H.atDate i.val).hits.length:=by
    intro i
    unfold physicalVolume
    rw [←H.state_agrees i]
    rfl
  rw [sum_congr rfl (fun i _=>eq i)]
  exact Fin.sum_univ_eq_sum_range (fun t=>(H.atDate t).hits.length) H.dates

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.piece_partition
