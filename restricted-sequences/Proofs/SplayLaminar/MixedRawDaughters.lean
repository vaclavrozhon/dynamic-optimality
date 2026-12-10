import SplayLaminar.MixedOrdinaryDate
import SplayLaminar.MixedGeometricLayout
import SplayLaminar.MixedLossSites
import SplayLaminar.GeometricDestination

/-! Static daughters are the same input subtrees in either DFS order.
The concrete date of their entry is translated only along overlapping
subtrees. The actual source and receiver dates remain mixed. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder (Request request_in request_key request_branch color)
open SplayLaminar.Preorder.Retained (keys keys_mem)
open SplayLaminar.Preorder.Retained.Geometric (owner typed owner_spec name_in_ambient)
noncomputable section
local notation "G" => SplayLaminar.Preorder.Retained.Geometric.layout

abbrev branch (H:Execution) (a y:Nat) := Preorder.Retained.Geometric.branch H.toExecution a y

private theorem original_owner (H:Execution) (i:Fin H.dates) :
    (G H.toExecution).owner (H.originalDate i)=(layout H).owner i := by
  change (owner H.input (H.toExecution.word (H.originalDate i))).name=_
  rw [H.original_word]
  rfl

private theorem entry_data (H:Execution) {u} (um:u∈(layout H).roots) :
    (layout H).cut u < H.dates ∧ H.word ⟨(layout H).cut u, by
      obtain ⟨inP,root⟩:=by_root H um
      exact root ▸ (actual_entry H inP).1⟩=u ∧
    (H.row ((layout H).cut u)).tree=(owner H.input u).ambient := by
  obtain ⟨pm,r⟩:=by_root H um
  have name : u∈H.input := r ▸ (typed pm).whole.key_mem (name_in_ambient pm)
  have row:=(actual_entry H pm).2
  rw [r] at row
  exact ⟨(date_spec H name).1,(date_spec H name).2,row⟩

private def arrive (H:Execution) {u} (um:u∈(layout H).roots) : Fin H.dates :=
  ⟨(layout H).cut u,(entry_data H um).1⟩

private theorem old_entry (H:Execution) {u} (um:u∈(layout H).roots) :
    (H.originalDate (arrive H um)).val=(G H.toExecution).cut u := by
  change Preorder.Retained.Geometric.keyDate H.toExecution (H.word (arrive H um))=_
  exact congrArg _ (entry_data H um).2.1

private theorem resident_entry (H:Execution) {u y} (um:u∈(layout H).roots)
    (within:y∈(layout H).inside u) : y∈(H.row (arrive H um).val).tree := by
  change y∈(H.row ((layout H).cut u)).tree
  rw [(entry_data H um).2.2]
  exact keys_mem.1 within

private theorem cut_comparison (H:Execution) {u i y} (um:u∈(layout H).roots)
    (within:y∈(layout H).inside u) (hit:y∈(H.row i.val).tree) :
    ((H.originalDate i).val<(G H.toExecution).cut u ↔ i.val<(layout H).cut u) := by
  rw [←old_entry H um]
  exact H.original_order hit (resident_entry H um within)

private theorem owner_holds (H:Execution) (i:Fin H.dates) {y} (hit:y∈(H.row i.val).tree) :
    (layout H).owner i∈(layout H).roots ∧ y∈(layout H).inside ((layout H).owner i) := by
  let p:=owner H.input (H.word i)
  have ⟨pm,hm⟩:=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  change p.name∈(layout H).roots ∧ y∈Preorder.Retained.keys (owner H.input p.name).ambient
  change p∈Preorder.Retained.Geometric.all H.input at pm
  rw [rep_named H pm]
  refine ⟨in_roots H pm,keys_mem.2 ?_⟩
  have rowIn:=(H.subtree_row_mem (typed pm).whole i).2 ((typed pm).kept.retains hm)
  exact (request_branch ((same_requests _ _).mem_iff.mp rowIn)).key_mem hit

theorem branch_spec_of_member (H:Execution) (i:Fin H.dates) {y:Nat} (ym:y∈(H.row i.val).tree) :
    let P:=layout H
    let a:=P.owner i
    let C:=branch H a y
    y∈(owner H.input a).top ∨
      C∈P.roots ∧ P.parent C=a ∧ y∈P.inside C ∧ i.val<P.cut C ∧
      ((∀z∈P.inside C,H.word i<z) ∨ (∀z∈P.inside C,z<H.word i)) := by
  have old:=Preorder.Retained.Geometric.branch_spec_of_member H.toExecution (H.originalDate i)
    (y:=y) ((H.original_request i).symm ▸ ym)
  dsimp only at old ⊢
  rw [original_owner,H.original_word] at old
  rcases old with own|⟨um,parent,member,before,side⟩
  · exact .inl own
  · exact .inr ⟨um,parent,member,(cut_comparison H um member ym).1 before,side⟩

theorem branch_spec (H:Execution) (i:Fin H.dates) {y:Nat} (fresh:y∈H.freshNames i.val) :
    let P:=layout H
    let a:=P.owner i
    let C:=branch H a y
    y∈(owner H.input a).top ∨
      C∈P.roots ∧ P.parent C=a ∧ y∈P.inside C ∧ i.val<P.cut C ∧
      ((∀z∈P.inside C,H.word i<z) ∨ (∀z∈P.inside C,z<H.word i)) :=
  branch_spec_of_member H i ((H.mem_fresh i.isLt).1 fresh).2

theorem branch_color (H:Execution) (i j:Fin H.dates) {y z:Nat}
    (same:(layout H).owner i=(layout H).owner j) (fy:y∈H.freshNames i.val) (fz:z∈H.freshNames j.val)
    (oy:y∉(owner H.input ((layout H).owner i)).top) (oz:z∉(owner H.input ((layout H).owner j)).top) :
    Preorder.color (Preorder.Retained.keys (owner H.input ((layout H).owner i)).top) y=
        Preorder.color (Preorder.Retained.keys (owner H.input ((layout H).owner i)).top) z ↔
      branch H ((layout H).owner i) y=branch H ((layout H).owner j) z := by
  have old:=Preorder.Retained.Geometric.branch_color_of_member H.toExecution (H.originalDate i)
    (H.originalDate j) (y:=y) (z:=z) (by simpa only [original_owner] using same)
    ((H.original_request i).symm ▸ ((H.mem_fresh i.isLt).1 fy).2)
    ((H.original_request j).symm ▸ ((H.mem_fresh j.isLt).1 fz).2)
    (by simpa only [original_owner] using oy) (by simpa only [original_owner] using oz)
  simpa only [original_owner] using old

theorem branch_cross (H:Execution) (s:H.RawLoss)
    (distinct:(layout H).owner s.donor≠(layout H).owner s.receipt) :
    let P:=layout H
    let a:=P.owner s.donor
    let b:=P.owner s.receipt
    s.name∉(owner H.input a).top ∧ P.cut (branch H a s.name) ≤ s.receipt.val ∧
      P.cut b ≤ s.receipt.val ∧ s.donor.val<P.cut b := by
  let i:=s.donor
  let j:=s.receipt
  have yi:=((H.mem_fresh i.isLt).1 s.name_at_donor).2
  have yj:=(H.fresh_iff j.isLt s.next.second).1 s.name_fresh
  have old:=Preorder.Retained.Geometric.branch_cross_of_rows H.toExecution ((H.original_order yi yj).2 s.next.lt)
    ((H.original_request i).symm ▸ yi) ((H.original_request j).symm ▸ yj)
    (by simpa only [original_owner] using distinct)
  dsimp only at old ⊢
  rw [original_owner,original_owner] at old
  have B:=(branch_spec_of_member H i yi).resolve_left old.1
  have P:=owner_holds H j yj
  have geC:=not_congr (cut_comparison H B.1 B.2.2.1 yj)
  have geP:=not_congr (cut_comparison H P.1 P.2 yj)
  simp only [not_lt] at geC geP
  exact ⟨old.1,geC.mp old.2.2.1,geP.mp old.2.2.2.2,(cut_comparison H P.1 P.2 yi).mp old.2.2.2.1⟩

theorem destination_branch_unique (H:Execution) (s t:H.RawLoss)
    (sd:(layout H).owner s.donor≠(layout H).owner s.receipt)
    (td:(layout H).owner t.donor≠(layout H).owner t.receipt)
    (so:s.name∉(owner H.input ((layout H).owner s.receipt)).top)
    (toff:t.name∉(owner H.input ((layout H).owner t.receipt)).top)
    (same:(layout H).owner s.donor=(layout H).owner t.donor)
    (dest:branch H ((layout H).owner s.receipt) s.name=branch H ((layout H).owner t.receipt) t.name) :
    branch H ((layout H).owner s.donor) s.name=branch H ((layout H).owner t.donor) t.name := by
  have si:=((H.mem_fresh s.donor.isLt).1 s.name_at_donor).2
  have sj:=(H.fresh_iff s.receipt.isLt s.next.second).1 s.name_fresh
  have ti:=((H.mem_fresh t.donor.isLt).1 t.name_at_donor).2
  have tj:=(H.fresh_iff t.receipt.isLt t.next.second).1 t.name_fresh
  have old:=Preorder.Retained.Geometric.destination_branch_unique_of_rows H.toExecution
    ((H.original_order si sj).2 s.next.lt) ((H.original_order ti tj).2 t.next.lt)
    ((H.original_request _).symm ▸ si) ((H.original_request _).symm ▸ sj)
    ((H.original_request _).symm ▸ ti) ((H.original_request _).symm ▸ tj)
    (by simpa only [original_owner] using sd) (by simpa only [original_owner] using td)
    (by simpa only [original_owner] using so) (by simpa only [original_owner] using toff)
    (by simpa only [original_owner] using same) (by simpa only [original_owner] using dest)
  simpa only [original_owner] using old

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.destination_branch_unique
