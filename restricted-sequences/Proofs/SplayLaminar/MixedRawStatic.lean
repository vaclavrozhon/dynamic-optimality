import SplayLaminar.MixedRawDaughters

/-! Schedule-only versions of the daughter facts. They apply to projected ranks in a larger dictionary. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder (Request request_in request_key request_branch color)
open SplayLaminar.Preorder.Retained (keys keys_mem)
open SplayLaminar.Preorder.Retained.Geometric (owner typed owner_spec name_in_ambient)
noncomputable section
local notation "G" => SplayLaminar.Preorder.Retained.Geometric.layout

private theorem row_original_owner (H:Execution) (i:Fin H.dates) :
    (G H.toExecution).owner (H.originalDate i)=(layout H).owner i := by
  change (owner H.input (H.toExecution.word (H.originalDate i))).name=_
  rw [H.original_word]
  rfl

private theorem row_entry_data (H:Execution) {u} (um:u∈(layout H).roots) :
    (layout H).cut u < H.dates ∧ H.word ⟨(layout H).cut u, by
      obtain ⟨inP,root⟩:=by_root H um
      exact root ▸ (actual_entry H inP).1⟩=u ∧
    (H.row ((layout H).cut u)).tree=(owner H.input u).ambient := by
  obtain ⟨pm,r⟩:=by_root H um
  have name : u∈H.input := r ▸ (typed pm).whole.key_mem (name_in_ambient pm)
  have row:=(actual_entry H pm).2
  rw [r] at row
  exact ⟨(date_spec H name).1,(date_spec H name).2,row⟩

private def row_arrive (H:Execution) {u} (um:u∈(layout H).roots) : Fin H.dates :=
  ⟨(layout H).cut u,(row_entry_data H um).1⟩

private theorem row_old_entry (H:Execution) {u} (um:u∈(layout H).roots) :
    (H.originalDate (row_arrive H um)).val=(G H.toExecution).cut u := by
  change Preorder.Retained.Geometric.keyDate H.toExecution (H.word (row_arrive H um))=_
  exact congrArg _ (row_entry_data H um).2.1

private theorem row_resident_entry (H:Execution) {u y} (um:u∈(layout H).roots)
    (within:y∈(layout H).inside u) : y∈(H.row (row_arrive H um).val).tree := by
  change y∈(H.row ((layout H).cut u)).tree
  rw [(row_entry_data H um).2.2]
  exact keys_mem.1 within

private theorem row_cut_comparison (H:Execution) {u i y} (um:u∈(layout H).roots)
    (within:y∈(layout H).inside u) (hit:y∈(H.row i.val).tree) :
    ((H.originalDate i).val<(G H.toExecution).cut u ↔ i.val<(layout H).cut u) := by
  rw [←row_old_entry H um]
  exact H.original_order hit (row_resident_entry H um within)

private theorem row_owner_holds (H:Execution) (i:Fin H.dates) {y} (hit:y∈(H.row i.val).tree) :
    (layout H).owner i∈(layout H).roots ∧ y∈(layout H).inside ((layout H).owner i) := by
  let p:=owner H.input (H.word i)
  have ⟨pm,hm⟩:=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  change p.name∈(layout H).roots ∧ y∈Preorder.Retained.keys (owner H.input p.name).ambient
  change p∈Preorder.Retained.Geometric.all H.input at pm
  rw [rep_named H pm]
  refine ⟨in_roots H pm,keys_mem.2 ?_⟩
  have rowIn:=(H.subtree_row_mem (typed pm).whole i).2 ((typed pm).kept.retains hm)
  exact (request_branch ((same_requests _ _).mem_iff.mp rowIn)).key_mem hit

theorem branch_color_of_member (H:Execution) (i j:Fin H.dates) {y z:Nat}
    (same:(layout H).owner i=(layout H).owner j) (fy:y∈(H.row i.val).tree) (fz:z∈(H.row j.val).tree)
    (oy:y∉(owner H.input ((layout H).owner i)).top) (oz:z∉(owner H.input ((layout H).owner j)).top) :
    Preorder.color (Preorder.Retained.keys (owner H.input ((layout H).owner i)).top) y=
        Preorder.color (Preorder.Retained.keys (owner H.input ((layout H).owner i)).top) z ↔
      branch H ((layout H).owner i) y=branch H ((layout H).owner j) z := by
  have old:=Preorder.Retained.Geometric.branch_color_of_member H.toExecution (H.originalDate i)
    (H.originalDate j) (y:=y) (z:=z) (by simpa only [row_original_owner] using same)
    ((H.original_request i).symm ▸ fy)
    ((H.original_request j).symm ▸ fz)
    (by simpa only [row_original_owner] using oy) (by simpa only [row_original_owner] using oz)
  simpa only [row_original_owner] using old

theorem branch_cross_of_rows (H:Execution) {i j:Fin H.dates} {y:Nat}
    (earlier:i<j) (yd:y∈(H.row i.val).tree) (yr:y∈(H.row j.val).tree)
    (different:(layout H).owner i≠(layout H).owner j) :
    let P:=layout H
    let a:=P.owner i
    let b:=P.owner j
    y∉(owner H.input a).top ∧ i.val < P.cut (branch H a y) ∧
      P.cut (branch H a y) ≤ j.val ∧ i.val < P.cut b ∧ P.cut b ≤ j.val := by
  have old:=Preorder.Retained.Geometric.branch_cross_of_rows H.toExecution ((H.original_order yd yr).2 earlier)
    ((H.original_request i).symm ▸ yd) ((H.original_request j).symm ▸ yr)
    (by simpa only [row_original_owner] using different)
  dsimp only at old ⊢
  rw [row_original_owner,row_original_owner] at old
  have B:=(branch_spec_of_member H i yd).resolve_left old.1
  have P:=row_owner_holds H j yr
  have geC:=not_congr (row_cut_comparison H B.1 B.2.2.1 yr)
  have geP:=not_congr (row_cut_comparison H P.1 P.2 yr)
  simp only [not_lt] at geC geP
  exact ⟨old.1,B.2.2.2.1,geC.mp old.2.2.1,(row_cut_comparison H P.1 P.2 yd).mp old.2.2.2.1,geP.mp old.2.2.2.2⟩

theorem destination_branch_unique_of_rows (H:Execution) {i j i' j':Fin H.dates} {y z:Nat}
    (ij:i<j) (ij':i'<j') (yi:y∈(H.row i.val).tree) (yj:y∈(H.row j.val).tree)
    (zi:z∈(H.row i'.val).tree) (zj:z∈(H.row j'.val).tree)
    (sd:(layout H).owner i≠(layout H).owner j) (td:(layout H).owner i'≠(layout H).owner j')
    (so:y∉(owner H.input ((layout H).owner j)).top) (toff:z∉(owner H.input ((layout H).owner j')).top)
    (same:(layout H).owner i=(layout H).owner i') (dest:branch H ((layout H).owner j) y=branch H ((layout H).owner j') z) :
    branch H ((layout H).owner i) y=branch H ((layout H).owner i') z := by
  have old:=Preorder.Retained.Geometric.destination_branch_unique_of_rows H.toExecution
    ((H.original_order yi yj).2 ij) ((H.original_order zi zj).2 ij')
    ((H.original_request _).symm ▸ yi) ((H.original_request _).symm ▸ yj)
    ((H.original_request _).symm ▸ zi) ((H.original_request _).symm ▸ zj)
    (by simpa only [row_original_owner] using sd) (by simpa only [row_original_owner] using td)
    (by simpa only [row_original_owner] using so) (by simpa only [row_original_owner] using toff)
    (by simpa only [row_original_owner] using same) (by simpa only [row_original_owner] using dest)
  simpa only [row_original_owner] using old

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.destination_branch_unique_of_rows
