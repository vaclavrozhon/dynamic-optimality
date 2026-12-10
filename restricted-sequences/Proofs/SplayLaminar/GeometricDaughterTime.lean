import SplayLaminar.GeometricDaughter
import SplayLaminar.GeometricLayout
import SplayLaminar.LossBlockColors
import SplayLaminar.LossRawSites

/-! A fresh name outside its issuing piece selects one literal hanging
input subtree. Its cut is later than the issuer, and a gap between two
distinct owners crosses both the hanging cut and the receiver-piece cut. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset Classical Execution
noncomputable section

private theorem block_avoids {T U:Tree} (bst:T.IsBST) (part:Top U T) {B:Tree×Tree}
    (bm:B∈blocks T T U) {x:Nat} (own:x∈U) : x∉B.1 := by
  induction part generalizing B x with
  | empty => exact (not_mem_nil _ own).elim
  | @grow p a b l r ls rs il ir =>
    rcases List.mem_append.1 bm with bl|br
    · have sub:=(block_spec (Top.self l) ls (IsBST_left_of_IsBST bst) bl).1
      intro inside
      have below:=lt_of_IsBST_left _ _ _ bst (sub.key_mem inside)
      rcases mem_node_iff.1 own with eq|left|right
      · omega
      · exact il (IsBST_left_of_IsBST bst) bl left inside
      · exact (lt_asymm below (gt_of_IsBST_right _ _ _ bst (rs.retains right))).elim
    · have sub:=(block_spec (Top.self r) rs (IsBST_right_of_IsBST bst) br).1
      intro inside
      have above:=gt_of_IsBST_right _ _ _ bst (sub.key_mem inside)
      rcases mem_node_iff.1 own with eq|left|right
      · omega
      · exact (lt_asymm above (lt_of_IsBST_left _ _ _ bst (ls.retains left))).elim
      · exact ir (IsBST_right_of_IsBST bst) br right inside

private def selectedBlock (q:Piece) (y:Nat) : Tree×Tree :=
  if h:∃B∈blocks q.ambient q.ambient q.top,y∈B.1 then h.choose else (.nil,.nil)

private theorem selectedBlock_spec {q:Piece} (part:Top q.top q.ambient)
    {y:Nat} (within:y∈q.ambient) (off:y∉q.top) :
    selectedBlock q y∈blocks q.ambient q.ambient q.top ∧ y∈(selectedBlock q y).1 := by
  have ex:=(key_or_block part within).resolve_left (fun m=>off (keys_mem.1 m))
  simpa [selectedBlock,ex] using ex.choose_spec

def branch (H:Execution) (a y:Nat) := rootKey (selectedBlock (owner H.input a) y).1

private theorem real_owner (H:Execution) (i:Fin H.dates) :
    owner H.input ((layout H).owner i)=owner H.input (H.word i) :=
  rep_named H (owner_spec H.inputBST (request_in (H.row_mem i.isLt))).1

private theorem row_in_owner (H:Execution) (i:Fin H.dates) :
    H.word i∈(owner H.input ((layout H).owner i)).top :=
  (real_owner H i).symm ▸ (owner_spec H.inputBST (request_in (H.row_mem i.isLt))).2

private theorem owner_piece (H:Execution) (i:Fin H.dates) :
    owner H.input ((layout H).owner i)∈all H.input :=
  (real_owner H i).symm ▸ (owner_spec H.inputBST (request_in (H.row_mem i.isLt))).1

private theorem entered (H:Execution) {p:Piece} (pm:p∈all H.input) {i:Fin H.dates} {y:Nat}
    (yp:y∈p.ambient) (yr:y∈(H.row i.val).tree) (early:keyDate H p.name ≤ i.val) : H.word i∈p.ambient := by
  have entry:=actual_entry H pm
  rcases early.eq_or_lt with eq|lt
  · rw [←entry.2,eq];exact request_key _
  · exact entry.2 ▸ ((H.after lt i.isLt).2 y (entry.2 ▸ yp) yr).key_mem (request_key _)

private theorem root_name (H:Execution) (i:Fin H.dates) :
    (owner H.input ((layout H).owner i)).name=(layout H).owner i :=
  congrArg Piece.name (real_owner H i)

/-- Literal selected block and its true top key; convenient when comparing
colors raised at two different dates in the same issuing piece. -/
private theorem choose_branch_of_member (H:Execution) (i:Fin H.dates) {y:Nat} (within:y∈(H.row i.val).tree)
    (off:y∉(owner H.input ((layout H).owner i)).top) :
    let q:=owner H.input ((layout H).owner i)
    let B:=selectedBlock q y
    B∈blocks q.ambient q.ambient q.top ∧ y∈B.1 ∧
    ∃p∈all H.input,p.ambient=B.1 ∧ prevPiece H.input p=q ∧
      p.name=branch H ((layout H).owner i) y := by
  let q:=owner H.input ((layout H).owner i)
  let B:=selectedBlock q y
  have qm:=owner_piece H i
  have c:=typed qm
  have yo:=(request_branch ((H.subtree_row_mem c.whole i).2 (c.kept.retains (row_in_owner H i)))).key_mem within
  obtain ⟨bm,yb⟩:=selectedBlock_spec c.kept yo off
  obtain ⟨p,pm,eq,par⟩:=daughter H.inputBST qm bm
  exact ⟨bm,yb,p,pm,eq,par,congrArg rootKey eq⟩

theorem branch_spec_of_member (H:Execution) (i:Fin H.dates) {y:Nat} (within:y∈(H.row i.val).tree) :
    let P:=layout H
    let a:=P.owner i
    let C:=branch H a y
    y∈(owner H.input a).top ∨
      C∈P.roots ∧ P.parent C=a ∧ y∈P.inside C ∧ i.val<P.cut C ∧
      ((∀z∈P.inside C,H.word i<z) ∨ (∀z∈P.inside C,z<H.word i)) := by
  dsimp only
  by_cases own:y∈(owner H.input ((layout H).owner i)).top
  · exact .inl own
  right
  obtain ⟨bm,yb,p,pm,eq,par,name⟩:=choose_branch_of_member H i within own
  rw [←name]
  have c:=typed (owner_piece H i)
  have nope:H.word i∉p.ambient:=eq ▸ block_avoids (subtree_ordered c.whole H.inputBST) c.kept bm (row_in_owner H i)
  have yp:y∈p.ambient:=eq.symm ▸ yb
  have pred:(layout H).parent p.name=(layout H).owner i:=by
    change (prevPiece H.input (owner H.input p.name)).name=_
    rw [rep_named H pm,par,root_name]
  have inside:(layout H).inside p.name=keys p.ambient:=congrArg (fun t:Piece=>keys t.ambient) (rep_named H pm)
  rw [inside]
  refine ⟨in_roots H pm,pred,keys_mem.2 yp,lt_of_not_ge (fun past=>nope (entered H pm yp within past)),?_⟩
  have all:=request_in (H.row_mem i.isLt)
  have wh:=(typed pm).whole
  rcases lt_or_ge (H.word i) y with low|high
  · left;intro z zm;apply lt_of_not_ge;intro bad
    exact nope (whole_convex H.inputBST wh (keys_mem.1 zm) yp all bad low.le)
  · right;intro z zm;apply lt_of_not_ge;intro bad
    exact nope (whole_convex H.inputBST wh yp (keys_mem.1 zm) all high bad)

theorem branch_color_of_member (H:Execution) (i j:Fin H.dates) {y z:Nat}
    (same:(layout H).owner i=(layout H).owner j) (fy:y∈(H.row i.val).tree) (fz:z∈(H.row j.val).tree)
    (oy:y∉(owner H.input ((layout H).owner i)).top) (oz:z∉(owner H.input ((layout H).owner j)).top) :
    color (keys (owner H.input ((layout H).owner i)).top) y=color (keys (owner H.input ((layout H).owner i)).top) z ↔
      branch H ((layout H).owner i) y=branch H ((layout H).owner j) z := by
  obtain ⟨b,yb,p,pm,pe,_,pn⟩:=choose_branch_of_member H i fy oy
  obtain ⟨d,zd,q,qm,qe,_,qn⟩:=choose_branch_of_member H j fz oz
  rw [←same] at d zd qe
  have piece:=typed (owner_piece H i)
  rw [block_color_iff (subtree_ordered piece.whole H.inputBST) piece.kept b d yb zd,←pn,←qn]
  constructor
  · intro eq;exact congrArg rootKey (pe.trans ((congrArg Prod.fst eq).trans qe.symm))
  · intro names
    have eq:=name_unique H.inputBST pm qm names
    have sameAmbient:=(pe.symm.trans (congrArg Piece.ambient eq)).trans qe
    exact (block_color_iff (subtree_ordered piece.whole H.inputBST) piece.kept b d yb (sameAmbient ▸ yb)).1 rfl

/-- An actual transfer whose receiver lies in a different piece first crosses
the immediate daughter of the donor, then the piece of the receiver. -/
theorem branch_cross_of_rows (H:Execution) {i j:Fin H.dates} {y:Nat}
    (earlier:i<j) (yd:y∈(H.row i.val).tree) (yr:y∈(H.row j.val).tree)
    (different:(layout H).owner i≠(layout H).owner j) :
    let P:=layout H
    let a:=P.owner i
    let b:=P.owner j
    y∉(owner H.input a).top ∧ i.val < P.cut (branch H a y) ∧
      P.cut (branch H a y) ≤ j.val ∧ i.val < P.cut b ∧ P.cut b ≤ j.val := by
  dsimp only
  let q:=owner H.input ((layout H).owner i)
  let r:=owner H.input ((layout H).owner j)
  have qm:=owner_piece H i
  have rm:=owner_piece H j
  have qc:=typed qm
  have rc:=typed rm
  have ii:H.word i∈q.top:=row_in_owner H i
  have jr:H.word j∈r.top:=row_in_owner H j
  have chain: WholeSubtree (H.row j.val).tree (H.row i.val).tree :=(H.after earlier j.isLt).2 y yd yr
  have ir: H.word j∈(H.row i.val).tree:=chain.key_mem (request_key _)
  have qrow:=request_branch ((H.subtree_row_mem qc.whole i).2 (qc.kept.retains ii))
  have jq:H.word j∈q.ambient:=qrow.key_mem ir
  have rowj:=(H.subtree_row_mem qc.whole j).2 jq
  have miss:H.word j∉q.top:=by
    intro m
    exact different ((root_name H i).symm.trans ((owner_iff H qm j).2 m).symm)
  have off:y∉q.top:=fun own=>miss (qc.kept.closed (subtree_ordered qc.whole H.inputBST) _ rowj _ own yr)
  obtain ⟨bm,yb,p,pm,pa,_,pb⟩:=choose_branch_of_member H i yd off
  obtain ⟨F,fm,jf⟩:=(key_or_block qc.kept jq).resolve_left (fun m=>miss (keys_mem.1 m))
  have fsub:=trans_whole (block_spec (Top.self _) qc.kept (subtree_ordered qc.whole H.inputBST) fm).1 qc.whole
  have yf:= (request_branch ((H.subtree_row_mem fsub j).2 jf)).key_mem yr
  have eq: F=selectedBlock q y:=
    (block_color_iff (subtree_ordered qc.whole H.inputBST) qc.kept fm bm yf yb).1 rfl
  have jp:H.word j∈p.ambient:=pa.symm ▸ eq ▸ jf
  have ry:= (request_branch ((H.subtree_row_mem rc.whole j).2 (rc.kept.retains jr))).key_mem yr
  have cutb:keyDate H r.name≤j.val:=first_in H rm (rc.kept.retains jr)
  have prior:i.val<keyDate H r.name:=by
    apply lt_of_not_ge
    intro past
    have ri:=entered H rm ry yd past
    have riq:=(H.subtree_row_mem rc.whole i).2 ri
    have retained:=rc.kept.closed (subtree_ordered rc.whole H.inputBST) _ riq _ jr ir
    exact different (((owner_iff H rm i).2 retained).trans (root_name H j))
  have lower:=((branch_spec_of_member H i yd).resolve_left off).2.2.2.1
  exact ⟨off,lower,(pb ▸ first_in H pm jp),(root_name H j ▸ prior),(root_name H j ▸ cutb)⟩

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
    color (keys (owner H.input ((layout H).owner i)).top) y=color (keys (owner H.input ((layout H).owner i)).top) z ↔
      branch H ((layout H).owner i) y=branch H ((layout H).owner j) z :=
  branch_color_of_member H i j same ((H.mem_fresh i.isLt).1 fy).2 ((H.mem_fresh j.isLt).1 fz).2 oy oz

theorem branch_cross (H:Execution) (s:H.RawLoss)
    (different:(layout H).owner s.donor≠(layout H).owner s.receipt) :
    let P:=layout H
    let a:=P.owner s.donor
    let b:=P.owner s.receipt
    s.name∉(owner H.input a).top ∧ P.cut (branch H a s.name) ≤ s.receipt.val ∧
      P.cut b ≤ s.receipt.val ∧ s.donor.val<P.cut b := by
  have h:=branch_cross_of_rows H s.next.lt ((H.mem_fresh s.donor.isLt).1 s.name_at_donor).2
    ((H.fresh_iff s.receipt.isLt s.next.second).1 s.name_fresh) different
  exact ⟨h.1,h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.branch_spec
#print axioms SplayLaminar.Preorder.Retained.Geometric.branch_cross
#print axioms SplayLaminar.Preorder.Retained.Geometric.branch_spec_of_member
#print axioms SplayLaminar.Preorder.Retained.Geometric.branch_color_of_member
#print axioms SplayLaminar.Preorder.Retained.Geometric.branch_cross_of_rows
