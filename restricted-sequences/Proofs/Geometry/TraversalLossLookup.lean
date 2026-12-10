import Geometry.TraversalLossProjected
import Geometry.TraversalLossPiece

/-! Order of true Greedy donor queries in a common virgin subtree
and the physical two-tip witness for every projected occupancy. -/
namespace DequeTraversal.Trace
open Finset BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained.Geometric
noncomputable section
variable {n:Nat} {A:Trace n} {H:Execution}

def Passage.donor {a u:Nat} (w:A.Passage H a u) (S:A.StaticSchedule H) : Fin H.dates :=
  ⟨w.site.donor,S.dates ▸ A.hit_time w.site.gap.1⟩

theorem Passage.entry_subtree {a u:Nat} (w:A.Passage H a u) (S:A.StaticSchedule H)
    (um:u∈(layout H).roots) :
    WholeSubtree (H.row ((layout H).cut ((layout H).parent u))).tree (H.row w.site.donor).tree := by
  have nest:=geometric_nested H
  have d:=nest.parent_mem um
  have mem:=(trees H).ambient d (nest.includes um w.member)
  exact (H.after w.old ((trees H).entry d)).2 w.site.val.2 (S.subtree w.site.gap.1) mem

theorem donor_order (S:A.StaticSchedule H) {a b u v:Nat} (ur:u∈(layout H).roots)
    (vr:v∈(layout H).roots) (ar:a∈(layout H).roots)
    (same:(layout H).parent u=(layout H).parent v) (earlier:(layout H).cut a<(layout H).cut b)
    (w:A.Passage H a u) (z:A.Passage H b v) : w.donor S < z.donor S := by
  let geo:=trees H
  let e:Fin H.dates:=⟨(layout H).cut a,geo.entry ar⟩
  obtain ⟨T,U,ambient,part,inpiece⟩:=geo.piece ar
  have wi : (layout H).owner (w.donor S)=a := w.issuer
  have zi : (layout H).owner (z.donor S)=b := z.issuer
  have wa:=(inpiece (w.donor S)).mp wi
  have we:=(inpiece e).mp (geo.at_entry ar)
  by_contra no
  rcases lt_or_eq_of_le (le_of_not_gt no) with rev|eq
  · have cutB:=geo.start (z.donor S)
    rw [zi] at cutB
    have bound:(layout H).cut a≤(z.donor S).val:=earlier.le.trans cutB
    obtain ⟨lo,hi,_,span⟩:=H.subtree_window ambient
    have low:=during_mem.mp ((span e).mpr (part.retains we))
    have high:=during_mem.mp ((span (w.donor S)).mpr (part.retains wa))
    have inside : H.word (z.donor S)∈T := (span _).mp (during_mem.mpr
      ⟨low.1.trans bound,(show (z.donor S).val<(w.donor S).val from rev).trans high.2⟩)
    have f:=w.entry_subtree S ur
    have g:=z.entry_subtree S vr
    rw [same] at f
    have chain:=(H.after rev (w.donor S).isLt).2 _ (g.key_mem (request_key _)) (f.key_mem (request_key _))
    have belong:=part.closed (subtree_bst H.inputBST ambient) (H.row (z.donor S).val)
      ((H.subtree_row_mem ambient _).mpr inside) _ wa (chain.key_mem (request_key _))
    exact earlier.ne (congrArg (layout H).cut (((inpiece _).mpr belong).symm.trans zi))
  · have ow:=congrArg (layout H).owner eq
    rw [wi,zi] at ow
    exact earlier.ne (congrArg (layout H).cut ow.symm)

theorem projected_bracket (S:A.StaticSchedule H) {j:Nat} (l r b:A.ArmSite H j)
    (lr:(layout H).cut l.val.1=(layout H).cut r.val.1)
    (ld:(layout H).parent l.val.2=(layout H).parent b.val.2)
    (rd:(layout H).parent r.val.2=(layout H).parent b.val.2)
    (earlier:(layout H).cut l.val.1<(layout H).cut b.val.1)
    (lc:l.val.2<b.val.2) (cr:b.val.2<r.val.2) :
    ∃w∈A.contactSites, (layout H).cut (staticOwner H w.1)=(layout H).cut l.val.1 ∧
      w.2=b.evidence.site.val.2 := by
  let P:=layout H
  have geo:=trees H
  have nest:=geometric_nested H
  obtain ⟨la,lu,ll,_⟩:=l.info
  obtain ⟨ra,ru,rl,_⟩:=r.info
  obtain ⟨ba,bu,bl,_⟩:=b.info
  have same: l.val.1=r.val.1 := (geometric_coordinates H).inject la ra lr
  let wl:=l.evidence
  let wr:=r.evidence
  let wb:=b.evidence
  let D:=P.parent b.val.2
  have rootD : D∈P.roots:=nest.parent_mem bu
  let e:Fin H.dates := ⟨P.cut D,geo.entry rootD⟩
  have t₁:=donor_order S lu bu la ld earlier wl wb
  have t₂:=donor_order S ru bu ra rd (lt_of_eq_of_lt lr.symm earlier) wr wb
  have ab:=geo.order lu bu (ll.trans bl.symm) lc wl.member wb.member
  have bc:=geo.order bu ru (bl.trans rl.symm) cr wb.member wr.member
  have lm:=nest.includes lu wl.member
  have rm:=nest.includes ru wr.member
  rw [ld] at lm
  rw [rd] at rm
  obtain ⟨T,U,ambient,part,inpiece⟩:=geo.piece la
  have li:=(inpiece (wl.donor S)).mp wl.issuer
  have ri:=(inpiece (wr.donor S)).mp (wr.issuer.trans same.symm)
  obtain ⟨g,_,_,gu,hit⟩:=A.bracket_in_piece S ambient part (entry:=e) li ri
    (max_lt t₁ t₂) wb.old wl.site.gap.1 wr.site.gap.1 wb.site.gap.1
    (geo.ambient rootD lm) (geo.ambient rootD rm) ab bc
  exact ⟨⟨g.val,wb.site.val.2⟩,A.mem_contactSites.mpr hit,
    congrArg P.cut ((inpiece g).mpr gu),rfl⟩

end
end DequeTraversal.Trace
