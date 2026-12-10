import SplayLaminar.SparseGeometricColors
import SplayLaminar.SparseRetainedUpper
import SplayLaminar.SparseRetainedRaw
import SplayLaminar.GeometricLayout

/-! Native fine-cell prices on the 1024-geometric partition for a
partial word. The selected names are arbitrary encountered real ranks,
including those never accessed in the word. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder.Retained
open Geometric
noncomputable section

theorem geometric_dates (E:PartialExecution) (f:Fin E.dates→Nat) :
    ((all E.input).map (fun p=>∑i∈dateSet E p.top,f i)).sum=∑i:Fin E.dates,f i := by
  have mapped:=List.map_congr_left (l:=all E.input) (fun p _=>date_sum E p.top f)
  rw [mapped]
  calc
    _=∑t∈E.skeleton.allRows,atNatural E f t:=Geometric.date_partition E.skeleton (atNatural E f)
    _=∑i∈dateSet E E.input,f i:=by
      rw [date_sum E,show datesOf E.skeleton E.input=E.skeleton.allRows from E.skeleton.rows_all]
    _=_:=by rw [root_dates]

theorem key_population (T:Tree) (bst:T.IsBST) : ((all T).map (fun p=>(keys p.top).card)).sum=(keys T).card := by
  have mapped:=List.map_congr_left (l:=all T) (fun p (m:p∈all T)=>
    size_mass (subtree_ordered (typed m).whole bst) (typed m).kept)
  rw [mapped,all,parts_mass,size_mass bst (Top.self _)]

def projectedFine (E:PartialExecution) (pos:0<E.dates) (p:Piece) :=
  ∑i∈dateSet E p.top,((E.names i).image (fun y=>color (keys p.top) (E.project pos y))).card

theorem projected_piece (E:PartialExecution) {p:Piece} (m:p∈all E.input) (pos:0<E.dates) :
    projectedFine E pos p ≤ 3*sites E p.top (keys p.top) := by
  rw [sites,Finset.mul_sum]
  exact sum_le_sum (fun i _ => E.projected_palette pos
    (fun _ ym=>(typed m).whole.key_mem ((typed m).kept.retains (keys_mem.1 ym))))

theorem sparse_piece (E:PartialExecution) {p:Piece} (m:p∈all E.input) (e:Nat) :
    e*sites E p.top (keys p.top) ≤ scale e*(2050*(keys p.top).card+partners E p.top)+units E p.top := by
  have old:=typed m
  have fork:2*(forksOf p.top).card+1≤2047:=by have h:=old.forks;dsimp [base] at h;omega
  have nc:0<(keys p.top).card:=card_pos.2 ⟨p.name,keys_mem.2 (name_in_top m)⟩
  have card (Z D:Finset Nat) : (Z.image (color D)).card≤2*D.card+1:=
    (card_le_card (t:=range (2*D.card+1)) (fun c cm=>by obtain ⟨y,_,rfl⟩:=mem_image.1 cm;exact mem_range.2 (color_live D y))).trans_eq (card_range _)
  have fee:sites E p.top (forksOf p.top) ≤ 2047*(keys p.top).card := by
    calc
      _ ≤ ∑_∈dateSet E p.top,2047 := sum_le_sum (fun i _=>(card _ _).trans fork)
      _ = 2047*(dateSet E p.top).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (dateSet_card E _)
  have raw:=upper_price E old.whole old.kept (keys p.top) e
  apply raw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  omega

private theorem accumulate (L:List Piece) (N P V K:Piece→Nat) (e D:Nat)
    (price:∀p∈L,e*K p≤D*(2050*N p+P p)+V p) :
    e*(L.map K).sum≤D*(2050*(L.map N).sum+(L.map P).sum)+(L.map V).sum := by
  induction L with
  | nil => simp
  | cons p l ih =>
    have one:=price p (.head _)
    have tail:=ih (fun q qm=>price q (.tail _ qm))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    linarith only [one,tail]

set_option maxRecDepth 12000 in
theorem actual_fine_sum (E:PartialExecution) (e:Nat) :
    e*((all E.input).map (fun p=>sites E p.top (keys p.top))).sum ≤
      (2062*scale e)*E.dates + E.visits := by
  have fees:((all E.input).map (fun p=>partners E p.top)).sum=partners E E.input:=by
    rw [partners,root_dates];exact geometric_dates E _
  have vol:((all E.input).map (fun p=>units E p.top)).sum=units E E.input:=by
    rw [units,root_dates];exact geometric_dates E _
  have raw:=accumulate (all E.input) (fun p=>(keys p.top).card) (fun p=>partners E p.top)
    (fun p=>units E p.top) (fun p=>sites E p.top (keys p.top)) e (scale e) (fun p m=>sparse_piece E m e)
  rw [key_population _ E.inputBST,fees,vol] at raw
  have size:(keys E.input).card≤E.dates:=E.skeleton.all_names_size
  have small:=partners_le_dates E
  apply raw.trans (Nat.add_le_add _ (units_le_visits E))
  calc
    _ ≤ scale e*(2062*E.dates) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem projected_fine_sum (E:PartialExecution) (pos:0<E.dates) (e:Nat) :
    e*((all E.input).map (projectedFine E pos)).sum ≤
      (2062*scale (3*e))*E.dates+E.visits := by
  have sum (L:List Piece) (sub:∀p∈L,p∈all E.input) :
      (L.map (projectedFine E pos)).sum ≤ 3*(L.map (fun p=>sites E p.top (keys p.top))).sum := by
    induction L with
    | nil => simp
    | cons p l ih=>
      have one:=projected_piece E (sub p (.head _)) pos
      have tail:=ih (fun q qm=>sub q (.tail _ qm))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add one tail
  have bound:=Nat.mul_le_mul_left e (sum (all E.input) (fun _ m=>m))
  rw [←Nat.mul_assoc,Nat.mul_comm e 3] at bound
  exact bound.trans (actual_fine_sum E (3*e))

#print axioms actual_fine_sum
#print axioms projected_fine_sum
end
end SplayLaminar.Preorder.PartialExecution.Retained
