import SplayLaminar.MixedPartialReceipt
import SplayLaminar.MixedSparseProjection
import SplayLaminar.MixedGeometricTrees

/-! On an incomplete source preorder the actual target can be unrequested.
It retains its physical identity throughout. Its monotone projection
selects the column and is used only in the fixed input tree. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe
open Finset SplayLaminar.Mixed.Geometric
open SplayLaminar.Preorder (request_key)
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:PartialExecution) (pos:0<E.dates)

structure ProjectedGap (a u:Nat) where
  donor : Fin E.dates
  receipt : Fin E.dates
  target : Nat
  next : E.Recontact donor receipt target
  lost : E.Lost donor target
  activeDonor : E.Active donor target
  active : E.Active receipt target
  issuer : (layout E.skeleton).owner donor=a
  member : E.project pos target ∈ (layout E.skeleton).inside u
  before : donor.val < (layout E.skeleton).cut ((layout E.skeleton).parent u)
  after : (layout E.skeleton).cut ((layout E.skeleton).parent u) ≤ receipt.val

def ProjectedMark (a u:Nat) : Prop :=
  a∈(layout E.skeleton).roots ∧ u∈(layout E.skeleton).roots ∧
    (a=(layout E.skeleton).parent u ∨ Nonempty (E.ProjectedGap pos a u))

def projectionMarks (j:Nat) :=
  ((layout E.skeleton).roots ×ˢ (layout E.skeleton).roots).filter fun x=>
    (layout E.skeleton).level x.2=j ∧
      (x.1=(layout E.skeleton).parent x.2 ∨ Nonempty (E.ProjectedGap pos x.1 x.2))

@[simp] theorem mem_projectionMarks {j a u} :
    (a,u)∈E.projectionMarks pos j ↔ E.ProjectedMark pos a u ∧ (layout E.skeleton).level u=j := by
  simp only [projectionMarks,ProjectedMark,mem_filter,mem_product]
  tauto

def projectionSites (j:Nat) := (E.projectionMarks pos j).filter fun x=>x.1≠(layout E.skeleton).parent x.2
abbrev ProjectionSite (j:Nat) := ↥(E.projectionSites pos j)

variable {E pos}
theorem ProjectionSite.info {j:Nat} (x:E.ProjectionSite pos j) :
    x.val.1∈(layout E.skeleton).roots ∧ x.val.2∈(layout E.skeleton).roots ∧
    (layout E.skeleton).level x.val.2=j ∧ Nonempty (E.ProjectedGap pos x.val.1 x.val.2) := by
  have e:=mem_filter.mp x.property
  have h:=(E.mem_projectionMarks pos).mp e.1
  exact ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.resolve_left e.2⟩

def ProjectionSite.witness {j:Nat} (x:E.ProjectionSite pos j) := x.info.2.2.2.some

theorem ProjectionSite.name_injective {j:Nat} :
    Function.Injective (fun x:E.ProjectionSite pos j=>x.witness.target) := by
  intro l r same
  change l.witness.target=r.witness.target at same
  obtain ⟨la,lu,ll,_⟩:=l.info
  obtain ⟨ra,ru,rl,_⟩:=r.info
  have eq:=(geometric_coordinates E.skeleton).separate lu ru (ll.trans rl.symm)
    l.witness.member (same ▸ r.witness.member)
  have dt:=congrArg (fun u=>(layout E.skeleton).cut ((layout E.skeleton).parent u)) eq
  have d:=l.witness.next.same_gap (same ▸ r.witness.next) l.witness.before l.witness.after
    (dt ▸ r.witness.before) (dt ▸ r.witness.after)
  exact Subtype.ext (Prod.ext (l.witness.issuer.symm.trans
    ((congrArg (layout E.skeleton).owner d.1).trans r.witness.issuer)) eq)

theorem ProjectedGap.row_mem {a u} (w:E.ProjectedGap pos a u) :
    E.project pos w.target ∈ (E.skeleton.row w.donor.val).tree :=
  (E.project_cell pos _ _ (E.global_of_active w.activeDonor)).mp w.activeDonor

theorem ProjectedGap.start_subtree {a u} (w:E.ProjectedGap pos a u)
    (ur:u∈(layout E.skeleton).roots) :
    WholeSubtree (E.skeleton.row ((layout E.skeleton).cut ((layout E.skeleton).parent u))).tree
      (E.skeleton.row w.donor.val).tree := by
  have nest:=geometric_nested E.skeleton
  have d:=nest.parent_mem ur
  exact (E.skeleton.after w.before ((trees E.skeleton).entry d)).2 _ w.row_mem
    ((trees E.skeleton).ambient d (nest.includes ur w.member))

theorem ProjectionSite.advance {j:Nat} (x:E.ProjectionSite pos j) :
    j<(layout E.skeleton).level ((layout E.skeleton).parent x.val.2) ∧
      (x.val.1,(layout E.skeleton).parent x.val.2)∈
        E.projectionMarks pos ((layout E.skeleton).level ((layout E.skeleton).parent x.val.2)) := by
  let P:=layout E.skeleton
  let w:=x.witness
  have nest:=geometric_nested E.skeleton
  obtain ⟨ar,ur,l,_⟩:=x.info
  have d:=nest.parent_mem ur
  have nonroot:P.parent x.val.2≠x.val.2:=by
    intro e
    have z:=nest.parent_first ur e
    have before:=w.before
    change w.donor.val<P.cut (P.parent x.val.2) at before
    rw [e,z] at before
    omega
  refine ⟨lt_of_eq_of_lt l.symm (nest.parent_level ur nonroot),(E.mem_projectionMarks pos).mpr
    ⟨⟨ar,d,?_⟩,rfl⟩⟩
  by_cases immediate:x.val.1=P.parent (P.parent x.val.2)
  · exact Or.inl immediate
  · right
    have mem:=nest.includes ur w.member
    have old:=fresh_parent_before E.skeleton d w.row_mem mem w.before
      (fun eq=>immediate (w.issuer.symm.trans eq))
    exact ⟨{w with member:=mem,before:=old,after:=(nest.earlier d).trans w.after}⟩

theorem projection_exceptions (E:PartialExecution) (pos:0<E.dates) (j:Nat) :
    (E.projectionMarks pos j).card ≤ Fintype.card (E.ProjectionSite pos j)+
      ((layout E.skeleton).roots.filter (fun u=>(layout E.skeleton).level u=j)).card := by
  let P:=layout E.skeleton
  let cols:=P.roots.filter (fun u=>P.level u=j)
  let trivial:=cols.image (fun u=>(P.parent u,u))
  have sub:E.projectionMarks pos j⊆E.projectionSites pos j∪trivial:=by
    rintro ⟨a,u⟩ hm
    have h:=(E.mem_projectionMarks pos).mp hm
    by_cases e:a=P.parent u
    · exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨h.1.2.1,h.2⟩,Prod.ext e.symm rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,e⟩)
  have b:=(card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simpa only [ProjectionSite,Fintype.card_coe] using b

/-- Two old true donors that feed the same yet-virgin piece are temporally
ordered exactly as their two distinct old pieces. -/
theorem projection_donor_order {a b u v:Nat} (ur:u∈(layout E.skeleton).roots)
    (vr:v∈(layout E.skeleton).roots) (ar:a∈(layout E.skeleton).roots)
    (same:(layout E.skeleton).parent u=(layout E.skeleton).parent v)
    (earlier:(layout E.skeleton).cut a<(layout E.skeleton).cut b)
    (w:E.ProjectedGap pos a u) (z:E.ProjectedGap pos b v) : w.donor<z.donor := by
  let H:=E.skeleton
  let geo:=trees H
  let e:Fin H.dates:=⟨(layout H).cut a,geo.entry ar⟩
  obtain ⟨T,U,ambient,part,inpiece⟩:=geo.piece ar
  have wa:=(inpiece w.donor).mp w.issuer
  have we:=(inpiece e).mp (geo.at_entry ar)
  by_contra no
  rcases lt_or_eq_of_le (le_of_not_gt no) with rev|eq
  · have cutB:=geo.start z.donor
    rw [z.issuer] at cutB
    have bound:(layout H).cut a≤z.donor.val:=earlier.le.trans cutB
    obtain ⟨lo,hi,_,span⟩:=H.subtree_window ambient
    have low:=during_mem.mp ((span e).mpr (part.retains we))
    have high:=during_mem.mp ((span w.donor).mpr (part.retains wa))
    have inside : H.word z.donor∈T := (span _).mp (during_mem.mpr
      ⟨low.1.trans bound,(show z.donor.val<w.donor.val from rev).trans high.2⟩)
    have f:=w.start_subtree ur
    have g:=z.start_subtree vr
    rw [same] at f
    have chain:=(H.after rev w.donor.isLt).2 _ (g.key_mem (request_key _)) (f.key_mem (request_key _))
    have belong:=part.closed (subtree_bst H.inputBST ambient) (H.row z.donor.val)
      ((same_requests _ _).mem_iff.mp ((H.subtree_row_mem ambient z.donor).mpr inside)) _ wa (chain.key_mem (request_key _))
    exact earlier.ne (congrArg (layout H).cut (((inpiece _).mpr belong).symm.trans z.issuer))
  · have ow:=congrArg (layout H).owner eq
    rw [w.issuer,z.issuer] at ow
    exact earlier.ne (congrArg (layout H).cut ow.symm)

end
end SplayLaminar.Mixed.PartialExecution
