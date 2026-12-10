import SplayLaminar.MixedProjected
import SplayLaminar.RetainedTop

namespace SplayLaminar.Mixed.Execution.LossLayout
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
open SplayLaminar.Preorder (request_key)
noncomputable section
variable {H:Execution} (P:LossLayout H)

structure PieceTrees : Prop where
  entry : ∀ {u}, u∈P.roots → P.cut u < H.dates
  ambient : ∀ {u y}, u∈P.roots → y∈P.inside u → y∈(H.row (P.cut u)).tree
  order : ∀ {u v a b}, u∈P.roots → v∈P.roots → P.level u=P.level v →
    u<v → a∈P.inside u → b∈P.inside v → a<b
  piece : ∀ {a}, a∈P.roots → ∃T U:BinaryTree Nat, WholeSubtree T H.input ∧
    SplayLaminar.Preorder.Retained.Top U T ∧ ∀i : Fin H.dates,P.owner i=a ↔ H.word i∈U
  owner_mem : ∀i,P.owner i∈P.roots
  start : ∀i, P.cut (P.owner i) ≤ i.val
  at_entry : ∀ {a} (h:a∈P.roots),P.owner ⟨P.cut a,entry h⟩ = a

variable {P}
theorem PieceTrees.input_ancestor (geo:P.PieceTrees) (nest:P.Nested) {a u}
    (r:u∈P.roots) (w:P.Crossing a u) :
    WholeSubtree (H.row (P.cut (P.parent u))).tree (H.row w.donor.val).tree := by
  have old : ¬H.old w.donor.val w.target := fun ⟨t,lo,eq⟩ =>
    w.fresh ⟨t,lo.trans w.next.lt,eq⟩
  have inFirst := (H.fresh_iff w.donor.isLt w.next.first).1 old
  have inD := geo.ambient (nest.parent_mem r) (nest.includes r w.member)
  exact (H.after w.before (geo.entry (nest.parent_mem r))).2 w.target inFirst inD

theorem PieceTrees.donor_order (geo:P.PieceTrees) (nest:P.Nested) {a b u v}
    (ur:u∈P.roots) (vr:v∈P.roots) (same:P.parent u=P.parent v) (earlier:P.cut a<P.cut b)
    (w:P.Crossing a u) (z:P.Crossing b v) : w.donor < z.donor := by
  by_contra no
  have reverse := lt_or_eq_of_le (le_of_not_gt no)
  have ar : a∈P.roots := w.issuer ▸ geo.owner_mem w.donor
  have br : b∈P.roots := z.issuer ▸ geo.owner_mem z.donor
  rcases reverse with rev|eq
  · let e : Fin H.dates := ⟨P.cut a,geo.entry ar⟩
    obtain ⟨T,U,amb,part,m⟩ := geo.piece ar
    have we := (m e).mp (geo.at_entry ar)
    have wi := (m w.donor).mp w.issuer
    have cutB := geo.start z.donor
    rw [z.issuer] at cutB
    have ze : P.cut a ≤ z.donor.val := earlier.le.trans cutB
    obtain ⟨low,high,_,when⟩ := H.subtree_window amb
    have begin := during_mem.mp ((when e).mpr (part.retains we))
    have last := during_mem.mp ((when w.donor).mpr (part.retains wi))
    have mid : H.word z.donor∈T := (when z.donor).mp (during_mem.mpr
      ⟨begin.1.trans ze,(show z.donor.val < w.donor.val from rev).trans last.2⟩)
    have lD := geo.input_ancestor nest ur w
    have rD := geo.input_ancestor nest vr z
    rw [same] at lD
    have lkey := lD.key_mem (request_key _)
    have rkey := rD.key_mem (request_key _)
    have chain := (H.after rev w.donor.isLt).2 _ rkey lkey
    have zk : H.word z.donor∈U := part.closed (subtree_bst H.inputBST amb) (H.row z.donor.val)
      ((same_requests _ _).mem_iff.mp ((H.subtree_row_mem amb z.donor).mpr mid)) _ wi (chain.key_mem (request_key _))
    exact earlier.ne (congrArg P.cut (((m z.donor).mpr zk).symm.trans z.issuer))
  · have owner := congrArg P.owner eq
    rw [w.issuer,z.issuer] at owner
    exact earlier.ne (congrArg P.cut owner.symm)

end
end SplayLaminar.Mixed.Execution.LossLayout
