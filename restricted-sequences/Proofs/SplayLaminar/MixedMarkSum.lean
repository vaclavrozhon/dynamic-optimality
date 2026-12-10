import SplayLaminar.MixedGeometricTrees
import SplayLaminar.MixedMarkSites
import SplayLaminar.MixedLossPieceBracket
import SplayLaminar.LossNamedSample
import SplayLaminar.LossLiftBudget

namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
open SplayLaminar.Mixed.Execution
noncomputable section
attribute [local instance] Classical.propDecidable

theorem calendar_level {W:Type*} (H:Execution) (M:Nat→Finset (Nat×Nat)) (j:Nat)
    (X:Type*) [Fintype X] (old column name:X→Nat) (fees:Finset W)
    (time key:W→Nat)
    (ends:∀x,old x∈(layout H).roots ∧ column x∈(layout H).roots ∧ (layout H).level (column x)=j)
    (simple:∀x y,old x=old y→column x=column y→x=y)
    (unique:Function.Injective name)
    (baseline:(M j).card≤Fintype.card X+((layout H).roots.filter (fun u=>(layout H).level u=j)).card)
    (up:∀x,j<(layout H).level ((layout H).parent (column x)) ∧
      (old x,(layout H).parent (column x))∈M ((layout H).level ((layout H).parent (column x))))
    (bracket:∀l r b:X,old l=old r→
      (layout H).parent (column l)=(layout H).parent (column b)→
      (layout H).parent (column r)=(layout H).parent (column b)→
      (layout H).cut (old l)<(layout H).cut (old b)→column l<column b→column b<column r→
      ∃w∈fees,time w=(layout H).cut (old l) ∧ key w=name b)
    (q:Nat) (positive:0<q) :
    q*(M j).card ≤ 2*q*(∑e∈Ico (j+1) (levels H),(M e).card)+
      q*(1+q)*((layout H).roots.filter (fun u=>(layout H).level u=j)).card+fees.card := by
  let P:=layout H
  let row (x:X):=P.cut (old x)
  let cols:=P.roots.filter (fun u=>P.level u=j)
  have geo:=geometric_coordinates H
  have bound:=SplayLossSample.named_region fees row column name P.parent (H.dates+1) time key
    (fun x=>geo.bound (ends x).1)
    (fun x y eq=>simple x y (geo.inject (ends x).1 (ends y).1 eq))
    unique (fun l r b eq=>bracket l r b (geo.inject (ends l).1 (ends r).1 eq)) q positive
  have colBill : (univ.image column).card≤cols.card := by
    apply card_le_card
    intro v vm
    obtain ⟨x,_,rfl⟩:=mem_image.mp vm
    exact mem_filter.mpr (ends x).2
  have rowBill : (univ.image (fun x:X=>(P.parent (column x),row x))).card ≤
      ∑e∈Ico (j+1) (levels H),(M e).card := by
    let hi:=(Ico (j+1) (levels H)).biUnion M
    let code (v:Nat×Nat):=(v.2,P.cut v.1)
    have sub:univ.image (fun x:X=>(P.parent (column x),row x))⊆hi.image code:=by
      intro z zm
      obtain ⟨x,_,rfl⟩:=mem_image.mp zm
      have d: P.parent (column x)∈P.roots := (geometric_nested H).parent_mem (ends x).2.1
      exact mem_image.mpr ⟨(old x,P.parent (column x)),mem_biUnion.mpr
        ⟨_,mem_Ico.mpr ⟨(up x).1,within_levels H d⟩,(up x).2⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans card_biUnion_le)
  have upper:=Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (2*q) rowBill)
    (Nat.mul_le_mul_left (q*q) colBill)) fees.card
  calc
    q*(M j).card ≤ q*Fintype.card X+q*cols.card := by rw [←mul_add];exact Nat.mul_le_mul_left _ baseline
    _ ≤ _ := Nat.add_le_add_right (bound.trans upper) _
    _ = _ := by change 2*q*_+q*q*cols.card+_+q*cols.card=2*q*_+q*(1+q)*cols.card+_;ring

theorem calendar_budget (H:Execution) (M:Nat→Finset (Nat×Nat)) (fees k:Nat) (pos:0<k)
    (level:∀j q,0<q→q*(M j).card ≤ 2*q*(∑e∈Ico (j+1) (levels H),(M e).card)+
      q*(1+q)*((layout H).roots.filter (fun u=>(layout H).level u=j)).card+fees) :
    k*(∑j∈range (levels H),(M j).card)≤2*k*(1+k)*H.dates+2*fees := by
  have result:=SplayLossLift.parent_budget (levels H) H.dates fees k 1
    (fun i=>(M i).card) (fun i=>((layout H).roots.filter (fun u=>(layout H).level u=i)).card)
    (fun i _=>geometric_density H i)
  simp only [one_mul] at result
  apply result
  intro j _
  let q:=k*16^j
  have h:=level j q (Nat.mul_pos pos (by positivity))
  have relax : 2*q*(∑l∈Ico (j+1) (levels H),(M l).card) ≤
      4*q*(∑l∈Ico (j+1) (levels H),(M l).card) := by gcongr; norm_num
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right relax _) _)


private def visits (H:Execution) : Finset (Σ _:Fin H.dates,Nat) :=
  univ.sigma fun i=>(H.atDate i.val).hits.toFinset

private theorem visits_card (H:Execution) : (visits H).card ≤ H.rowCost H.allRows := by
  rw [visits,Finset.card_sigma]
  change _ ≤ ∑t∈range H.dates,(H.atDate t).hits.length
  rw [←Fin.sum_univ_eq_sum_range (fun t=>(H.atDate t).hits.length)]
  exact sum_le_sum (fun i _=>List.toFinset_card_le _)

private theorem bracket {H:Execution} {j:Nat} (l r b:(layout H).Site j)
    (lr:l.val.1=r.val.1)
    (ld:(layout H).parent l.val.2=(layout H).parent b.val.2)
    (rd:(layout H).parent r.val.2=(layout H).parent b.val.2)
    (early:(layout H).cut l.val.1<(layout H).cut b.val.1)
    (lc:l.val.2<b.val.2) (cr:b.val.2<r.val.2) :
    ∃w∈visits H,(layout H).cut ((layout H).owner w.1)=
      (layout H).cut l.val.1 ∧ w.2=((layout H).witness b).target := by
  let P:=layout H
  let geo:=trees H
  have nest:=geometric_nested H
  obtain ⟨la,lu,ll⟩:=l.info
  obtain ⟨ra,ru,rl⟩:=r.info
  obtain ⟨_,bu,bl⟩:=b.info
  let wl:=P.witness l
  let wr:=P.witness r
  let wb:=P.witness b
  have rootD:=nest.parent_mem bu
  let e:Fin H.dates:=⟨P.cut (P.parent b.val.2),geo.entry rootD⟩
  have t₁:=geo.donor_order nest lu bu ld early wl wb
  have t₂:=geo.donor_order nest ru bu rd (lt_of_eq_of_lt (congrArg P.cut lr.symm) early) wr wb
  have ab:=geo.order lu bu (ll.trans bl.symm) lc wl.member wb.member
  have bc:=geo.order bu ru (bl.trans rl.symm) cr wb.member wr.member
  have lm:=nest.includes lu wl.member
  have rm:=nest.includes ru wr.member
  rw [ld] at lm
  rw [rd] at rm
  obtain ⟨T,U,ambient,part,inpiece⟩:=geo.piece la
  have li:=(inpiece wl.donor).mp wl.issuer
  have ri:=(inpiece wr.donor).mp (wr.issuer.trans lr.symm)
  obtain ⟨g,_,_,gu,hit⟩:=H.bracket_in_piece ambient part (entry:=e) li ri
    (max_lt t₁ t₂) wb.before wl.next.first wr.next.first wb.next.first
    (geo.ambient rootD lm) (geo.ambient rootD rm) ab bc
  exact ⟨⟨g,wb.target⟩,mem_sigma.mpr ⟨mem_univ _,List.mem_toFinset.mpr hit.1⟩,
    congrArg P.cut ((inpiece g).mpr gu),rfl⟩

/-- Every genuine promoted loss is charged to a piece of the queried input
or an actual visited key on its mixed-order splay execution. -/
theorem mark_sum (H:Execution) (k:Nat) (pos:0<k) :
    k*(∑j∈range (levels H),((layout H).marks j).card) ≤
      2*k*(1+k)*H.dates+2*H.rowCost H.allRows := by
  let P:=layout H
  apply calendar_budget H P.marks (H.rowCost H.allRows) k pos
  intro j q qp
  let X:=P.Site j
  have h:=calendar_level H P.marks j X (fun x=>x.val.1) (fun x=>x.val.2)
    (fun x=>(P.witness x).target) (visits H) (fun w=>P.cut (P.owner w.1)) Sigma.snd
    (fun x=>x.info) (fun _ _ a u=>Subtype.ext (Prod.ext a u))
    (LossLayout.Site.name_injective (geometric_coordinates H))
    (LossLayout.baseline (P:=P) j) (fun x=>x.advance (geometric_nested H)) bracket q qp
  exact h.trans (Nat.add_le_add_left (visits_card H) _)

theorem mark_sum_four (H:Execution) (k:Nat) (pos:0<k) :
    k*(∑j∈range (levels H),((layout H).marks j).card) ≤
      2*k*(1+2*k)*H.dates+4*H.rowCost H.allRows := by
  have h := mark_sum H k pos
  apply h.trans
  gcongr <;> omega

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.mark_sum
