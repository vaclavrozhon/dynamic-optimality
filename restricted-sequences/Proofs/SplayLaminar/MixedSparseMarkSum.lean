import SplayLaminar.MixedSparseProjected
import SplayLaminar.MixedPartialBracket
import SplayLaminar.MixedMarkSum

/-! Parent tables of physical losses on an arbitrary incomplete preorder.
The column belongs to the query dictionary, while the charged contact's
name belongs to the actual, potentially larger, Splay dictionary. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
open SplayLaminar.Mixed.Geometric
noncomputable section
variable {E:PartialExecution} {pos:0<E.dates}

def trueVisits (E:PartialExecution) : Finset (Σ _:Fin E.dates,Nat) :=
  univ.sigma (fun i=>(E.truePath i).toFinset)

theorem trueVisits_card (E:PartialExecution) : E.trueVisits.card≤E.visits := by
  rw [trueVisits,Finset.card_sigma]
  exact Finset.sum_le_sum (fun i _ => List.toFinset_card_le (E.truePath i))

theorem physical_projection_bracket {j} (l r b:E.ProjectionSite pos j)
    (lr:l.val.1=r.val.1)
    (ld:(layout E.skeleton).parent l.val.2=(layout E.skeleton).parent b.val.2)
    (rd:(layout E.skeleton).parent r.val.2=(layout E.skeleton).parent b.val.2)
    (early:(layout E.skeleton).cut l.val.1<(layout E.skeleton).cut b.val.1)
    (lc:l.val.2<b.val.2) (cr:b.val.2<r.val.2) :
    ∃w∈E.trueVisits,(layout E.skeleton).cut ((layout E.skeleton).owner w.1)=
      (layout E.skeleton).cut l.val.1 ∧ w.2=b.witness.target := by
  let H:=E.skeleton
  let P:=layout H
  let geo:=trees H
  have nest:=geometric_nested H
  obtain ⟨la,lu,ll,_⟩:=l.info
  obtain ⟨ra,ru,rl,_⟩:=r.info
  obtain ⟨ba,bu,bl,_⟩:=b.info
  let wl:=l.witness
  let wr:=r.witness
  let wb:=b.witness
  let D:=P.parent b.val.2
  have rootD : D∈P.roots:=nest.parent_mem bu
  let e:Fin H.dates:=⟨P.cut D,geo.entry rootD⟩
  have t₁:=projection_donor_order lu bu la ld early wl wb
  have t₂:=projection_donor_order ru bu ra rd (lt_of_eq_of_lt (congrArg P.cut lr.symm) early) wr wb
  have ab:=geo.order lu bu (ll.trans bl.symm) lc wl.member wb.member
  have bc:=geo.order bu ru (bl.trans rl.symm) cr wb.member wr.member
  have ay:wl.target<wb.target:=lt_of_not_ge (fun no=>ab.not_ge (E.project_mono pos no))
  have yb:wb.target<wr.target:=lt_of_not_ge (fun no=>bc.not_ge (E.project_mono pos no))
  have lm:=nest.includes lu wl.member
  have rm:=nest.includes ru wr.member
  rw [ld] at lm
  rw [rd] at rm
  obtain ⟨T,U,ambient,part,inpiece⟩:=geo.piece la
  have li:=(inpiece wl.donor).mp wl.issuer
  have ri:=(inpiece wr.donor).mp (wr.issuer.trans lr.symm)
  obtain ⟨g,_,_,gu,hit⟩:=E.bracket_in_piece ambient part (entry:=e) li ri
    (max_lt t₁ t₂) wb.before wl.next.first wr.next.first wb.next.first
    ((E.project_cell pos e _ (E.global_of_active wl.active)).2 (geo.ambient rootD lm))
    ((E.project_cell pos e _ (E.global_of_active wr.active)).2 (geo.ambient rootD rm)) ay yb
  exact ⟨⟨g,wb.target⟩,mem_sigma.mpr ⟨mem_univ _,List.mem_toFinset.mpr hit.1⟩,
    congrArg P.cut ((inpiece g).mpr gu),rfl⟩

/-- Tunable native upper bound on all universal active sparse-parent marks. -/
theorem projected_marks_budget (E:PartialExecution) (pos:0<E.dates) (k:Nat) (kp:0<k) :
    k*(∑j∈range (levels E.skeleton),(E.projectionMarks pos j).card) ≤
      2*k*(1+k)*E.dates+2*E.visits := by
  let H:=E.skeleton
  let P:=layout H
  apply SplayLaminar.Mixed.Geometric.calendar_budget H (E.projectionMarks pos) E.visits k kp
  intro j q qp
  let X:=E.ProjectionSite pos j
  have h:=SplayLaminar.Mixed.Geometric.calendar_level H (E.projectionMarks pos) j X
    (fun x=>x.val.1) (fun x=>x.val.2) (fun x=>x.witness.target) E.trueVisits
    (fun w=>P.cut (P.owner w.1)) Sigma.snd
    (fun x=>⟨x.info.1,x.info.2.1,x.info.2.2.1⟩)
    (fun _ _ a u=>Subtype.ext (Prod.ext a u)) ProjectionSite.name_injective
    (E.projection_exceptions pos j) (fun x=>x.advance) physical_projection_bracket q qp
  exact h.trans (Nat.add_le_add_left E.trueVisits_card _)

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.projected_marks_budget
