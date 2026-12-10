import SplayLaminar.GeometricDaughterTime
import SplayLaminar.GeometricPhysical

/-! A source-side daughter contains an entire later destination daughter.
Two labels with the same issuer and destination therefore determine the same
source-side daughter, even if the actual targets or dates differ. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset Classical Execution
noncomputable section

theorem daughters_disjoint (H:Execution) {u v z:Nat} (um:u∈(layout H).roots) (vm:v∈(layout H).roots)
    (same:(layout H).parent u=(layout H).parent v) (up:u≠(layout H).parent u)
    (vp:v≠(layout H).parent v) (zu:z∈(layout H).inside u) (zv:z∈(layout H).inside v) : u=v := by
  let P:=layout H
  let p:=owner H.input u
  let q:=owner H.input v
  have pm:=by_root H um
  have qm:=by_root H vm
  have nonroot {t:Nat} (m:t∈P.roots) (ne:t≠P.parent t) : (owner H.input t).ambient≠H.input := by
    intro eq
    apply ne
    change t=(prevPiece H.input (owner H.input t)).name
    rw [root_prev eq,(by_root H m).2]
  obtain ⟨mp,hp⟩:=parent_spec pm.1 (nonroot um up)
  obtain ⟨mq,hq⟩:=parent_spec qm.1 (nonroot vm vp)
  have eqp:=name_unique H.inputBST mp mq same
  rw [←eqp] at hq
  have pr:=typed mp
  have amb:p.ambient=q.ambient:=gaps_disjoint _ (subtree_ordered pr.whole H.inputBST) hp.2.2 hq.2.2
    (keys_mem.1 zu) (keys_mem.1 zv)
  exact pm.2.symm.trans ((congrArg rootKey amb).trans qm.2)

theorem donor_branch_covers_of_rows (H:Execution) {i j:Fin H.dates} {y:Nat}
    (earlier:i<j) (yi:y∈(H.row i.val).tree) (yj:y∈(H.row j.val).tree)
    (different:(layout H).owner i≠(layout H).owner j)
    (off:y∉(owner H.input ((layout H).owner j)).top) :
    (layout H).inside (branch H ((layout H).owner j) y) ⊆
      (layout H).inside (branch H ((layout H).owner i) y) := by
  let P:=layout H
  let C:=branch H (P.owner i) y
  let U:=branch H (P.owner j) y
  have d:=branch_cross_of_rows H earlier yi yj different
  have c:=(branch_spec_of_member H i yi).resolve_left d.1
  have u:=(branch_spec_of_member H j yj).resolve_left off
  have earlierCut:P.cut C<P.cut U:=d.2.2.1.trans_lt u.2.2.2.1
  have a:=by_root H c.1
  have b:=by_root H u.1
  have ca:(H.row (P.cut C)).tree=(owner H.input C).ambient:=by
    change (H.row (keyDate H C)).tree=(owner H.input C).ambient
    have e: (owner H.input C).name=C := a.2
    rw [←congrArg (fun v => (H.row (keyDate H v)).tree) e]
    exact (actual_entry H a.1).2
  have ua:(H.row (P.cut U)).tree=(owner H.input U).ambient:=by
    change (H.row (keyDate H U)).tree=(owner H.input U).ambient
    have e: (owner H.input U).name=U := b.2
    rw [←congrArg (fun v => (H.row (keyDate H v)).tree) e]
    exact (actual_entry H b.1).2
  have nested:=(H.after earlierCut ((trees H).entry u.1)).2 y
    ((trees H).ambient c.1 c.2.2.1) ((trees H).ambient u.1 u.2.2.1)
  rw [ca,ua] at nested
  exact fun _ zm=>keys_mem.2 (nested.key_mem (keys_mem.1 zm))

theorem donor_branch_covers (H:Execution) (s:H.RawLoss)
    (different:(layout H).owner s.donor≠(layout H).owner s.receipt)
    (off:s.name∉(owner H.input ((layout H).owner s.receipt)).top) :
    (layout H).inside (branch H ((layout H).owner s.receipt) s.name) ⊆
      (layout H).inside (branch H ((layout H).owner s.donor) s.name) :=
  donor_branch_covers_of_rows H s.next.lt ((H.mem_fresh s.donor.isLt).1 s.name_at_donor).2
    ((H.fresh_iff s.receipt.isLt s.next.second).1 s.name_fresh) different off

/-- This form depends only on the true input preorder. It can be used for
other BST access algorithms on that same preorder. -/
theorem destination_branch_unique_of_rows (H:Execution) {i j i' j':Fin H.dates} {y z:Nat}
    (ij:i<j) (ij':i'<j') (yi:y∈(H.row i.val).tree) (yj:y∈(H.row j.val).tree)
    (zi:z∈(H.row i'.val).tree) (zj:z∈(H.row j'.val).tree)
    (sd:(layout H).owner i≠(layout H).owner j) (td:(layout H).owner i'≠(layout H).owner j')
    (so:y∉(owner H.input ((layout H).owner j)).top) (toff:z∉(owner H.input ((layout H).owner j')).top)
    (same:(layout H).owner i=(layout H).owner i') (dest:branch H ((layout H).owner j) y=branch H ((layout H).owner j') z) :
    branch H ((layout H).owner i) y=branch H ((layout H).owner i') z := by
  let P:=layout H
  have sC:=(branch_spec_of_member H i yi).resolve_left (branch_cross_of_rows H ij yi yj sd).1
  have tC:=(branch_spec_of_member H i' zi).resolve_left (branch_cross_of_rows H ij' zi zj td).1
  have sU:=(branch_spec_of_member H j yj).resolve_left so
  have proper {a:Fin H.dates} {v:Nat} (eq:P.parent v=P.owner a) (lt:a.val<P.cut v) : v≠P.parent v := by
    intro vv
    have e:=vv.trans eq
    have bound:=owner_before H a
    rw [←e] at bound
    exact lt.not_ge bound
  exact daughters_disjoint H sC.1 tC.1 (sC.2.1.trans (same.trans tC.2.1.symm))
    (proper sC.2.1 sC.2.2.2.1) (proper tC.2.1 tC.2.2.2.1) sC.2.2.1
    (donor_branch_covers_of_rows H ij' zi zj td toff (dest ▸ sU.2.2.1))

theorem destination_branch_unique (H:Execution) (s t:H.RawLoss)
    (sd:(layout H).owner s.donor≠(layout H).owner s.receipt)
    (td:(layout H).owner t.donor≠(layout H).owner t.receipt)
    (so:s.name∉(owner H.input ((layout H).owner s.receipt)).top)
    (toff:t.name∉(owner H.input ((layout H).owner t.receipt)).top)
    (same:(layout H).owner s.donor=(layout H).owner t.donor)
    (dest:branch H ((layout H).owner s.receipt) s.name=branch H ((layout H).owner t.receipt) t.name) :
    branch H ((layout H).owner s.donor) s.name=branch H ((layout H).owner t.donor) t.name :=
  destination_branch_unique_of_rows H s.next.lt t.next.lt ((H.mem_fresh s.donor.isLt).1 s.name_at_donor).2
    ((H.fresh_iff s.receipt.isLt s.next.second).1 s.name_fresh) ((H.mem_fresh t.donor.isLt).1 t.name_at_donor).2
    ((H.fresh_iff t.receipt.isLt t.next.second).1 t.name_fresh) sd td so toff same dest

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.destination_branch_unique
#print axioms SplayLaminar.Preorder.Retained.Geometric.destination_branch_unique_of_rows
