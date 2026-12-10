import Geometry.TraversalLossSchedule
import SplayLaminar.GeometricPhysical
import SplayLaminar.LossNamedSample

/-! Universal Greedy receipt tables on the genuine input-tree size bands.
Only the rows, ranks and piece membership come from the static schedule. -/
namespace DequeTraversal.Trace
open Finset SplayLaminar.Preorder SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} (A:Trace n) (H:Execution)

def staticOwner (t:Nat) := (SplayLaminar.Preorder.Retained.Geometric.owner H.input (H.row t).key).name

structure Passage (a u:Nat) where
  site : A.Receipt
  issuer : staticOwner H site.donor=a
  member : site.val.2∈(layout H).inside u
  old : site.donor < (layout H).cut ((layout H).parent u)
  recent : (layout H).cut ((layout H).parent u) ≤ site.val.1

def ArmMark (a u:Nat) : Prop := a∈(layout H).roots ∧ u∈(layout H).roots ∧
  (a=(layout H).parent u ∨ Nonempty (A.Passage H a u))

def armMarks (j:Nat) := ((layout H).roots ×ˢ (layout H).roots).filter fun e =>
  (layout H).level e.2=j ∧ (e.1=(layout H).parent e.2 ∨ Nonempty (A.Passage H e.1 e.2))

@[simp] theorem mem_armMarks {a u j:Nat} : (a,u)∈A.armMarks H j ↔ A.ArmMark H a u ∧ (layout H).level u=j := by
  simp only [armMarks,mem_filter,mem_product,ArmMark]
  tauto

def activeMarks (j:Nat) := (A.armMarks H j).filter fun e=>e.1≠(layout H).parent e.2
abbrev ArmSite (j:Nat) := ↥(A.activeMarks H j)

variable {A H}
theorem ArmSite.info {j:Nat} (x:A.ArmSite H j) :
    x.val.1∈(layout H).roots ∧ x.val.2∈(layout H).roots ∧
    (layout H).level x.val.2=j ∧ Nonempty (A.Passage H x.val.1 x.val.2) := by
  have p:=mem_filter.mp x.property
  have m:=(A.mem_armMarks H).mp p.1
  exact ⟨m.1.1,m.1.2.1,m.2,m.1.2.2.resolve_left p.2⟩

def ArmSite.evidence {j:Nat} (x:A.ArmSite H j) := x.info.2.2.2.some

theorem ArmSite.unique_names {j:Nat} :
    Function.Injective (fun x:A.ArmSite H j => x.evidence.site.val.2) := by
  intro l r same
  change l.evidence.site.val.2 = r.evidence.site.val.2 at same
  have p:=l.info
  have q:=r.info
  have col:=(geometric_coordinates H).separate p.2.1 q.2.1 (p.2.2.1.trans q.2.2.1.symm)
    l.evidence.member (same ▸ r.evidence.member)
  have date:=congrArg (fun u=>(layout H).cut ((layout H).parent u)) col
  have site:=Receipt.same_cut same l.evidence.old l.evidence.recent (date ▸ r.evidence.old) (date ▸ r.evidence.recent)
  have owner:=congrArg (fun e:A.Receipt => staticOwner H e.donor) site
  exact Subtype.ext (Prod.ext (l.evidence.issuer.symm.trans (owner.trans r.evidence.issuer)) col)

theorem arm_promote (S:A.StaticSchedule H) {j:Nat} (x:A.ArmSite H j) :
    A.ArmMark H x.val.1 ((layout H).parent x.val.2) ∧ j<(layout H).level ((layout H).parent x.val.2) := by
  let w:=x.evidence
  let P:=layout H
  have geo:=geometric_nested H
  obtain ⟨ar,ur,lvl,_⟩:=x.info
  have dr:=geo.parent_mem ur
  have different:P.parent x.val.2≠x.val.2:=by
    intro eq
    have h:=geo.parent_first ur eq
    have d:=w.old
    change w.site.donor<P.cut (P.parent x.val.2) at d
    rw [eq,h] at d
    omega
  refine ⟨⟨ar,dr,?_⟩,lt_of_eq_of_lt lvl.symm (geo.parent_level ur different)⟩
  by_cases direct:x.val.1=P.parent (P.parent x.val.2)
  · exact .inl direct
  right
  let i:Fin H.dates:=⟨w.site.donor,S.dates ▸ A.hit_time w.site.gap.1⟩
  have loc : i.val<P.cut (P.parent (P.parent x.val.2)) :=
    fresh_parent_before H dr (i:=i) (S.subtree w.site.gap.1) (geo.includes ur w.member) w.old
      (fun eq=>direct (w.issuer.symm.trans eq))
  exact ⟨⟨w.site,w.issuer,geo.includes ur w.member,loc,(geo.earlier dr).trans w.recent⟩⟩

end
end DequeTraversal.Trace
