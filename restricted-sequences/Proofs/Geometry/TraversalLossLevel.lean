import Geometry.TraversalLossLookup

/-! The genuine Greedy parent recurrence on the original rank tree. -/
namespace DequeTraversal.Trace
open Finset SplayLaminar.Preorder SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {A:Trace n} {H:Execution}

theorem level_tariff (S:A.StaticSchedule H) (j q:Nat) (positive:0<q) :
    q*(A.armMarks H j).card ≤
      2*q*(∑e∈Ico (j+1) (levels H),(A.armMarks H e).card) +
      q*(1+q)*((layout H).roots.filter (fun u=>(layout H).level u=j)).card +
      A.contactSites.card := by
  let P:=layout H
  let X:=A.ArmSite H j
  let row (x:X) := P.cut x.val.1
  let col (x:X) := x.val.2
  let name (x:X) := x.evidence.site.val.2
  let source (w:Σ _:Nat,Nat) := P.cut (staticOwner H w.1)
  let key (w:Σ _:Nat,Nat) := w.2
  have co:=geometric_coordinates H
  have det (x y:X) (a:row x=row y) (u:col x=col y) : x=y :=
    Subtype.ext (Prod.ext (co.inject x.info.1 y.info.1 a) u)
  have bill:=SplayLossSample.named_region A.contactSites row col name P.parent (H.dates+1)
    source key (fun x=>co.bound x.info.1) det ArmSite.unique_names (projected_bracket S) q positive
  let columns:=P.roots.filter (fun u=>P.level u=j)
  have cols : (univ.image col).card ≤ columns.card := by
    apply card_le_card
    rintro u um
    obtain ⟨x,_,rfl⟩:=mem_image.mp um
    exact mem_filter.mpr ⟨x.info.2.1,x.info.2.2.1⟩
  have rows : (univ.image (fun x:X=>(P.parent (col x), row x))).card ≤
      ∑e∈Ico (j+1) (levels H),(A.armMarks H e).card := by
    let hi := (Ico (j+1) (levels H)).biUnion (A.armMarks H)
    let code (v:Nat×Nat) := (v.2,P.cut v.1)
    have sub : univ.image (fun x:X=>(P.parent (col x),row x)) ⊆ hi.image code := by
      intro z zm
      obtain ⟨x,_,rfl⟩:=mem_image.mp zm
      obtain ⟨m,l⟩:=arm_promote S x
      refine mem_image.mpr ⟨(x.val.1,P.parent (col x)),?_,rfl⟩
      exact mem_biUnion.mpr ⟨P.level (P.parent (col x)),mem_Ico.mpr ⟨l,within_levels H m.2.1⟩,
        (A.mem_armMarks H).mpr ⟨m,rfl⟩⟩
    exact (card_le_card sub).trans (card_image_le.trans card_biUnion_le)
  have small : (A.armMarks H j).card ≤ Fintype.card X + columns.card := by
    let immed := columns.image fun u=>(P.parent u,u)
    have sub : A.armMarks H j ⊆ A.activeMarks H j ∪ immed := by
      rintro ⟨a,u⟩ h
      have old:=(A.mem_armMarks H).mp h
      by_cases eq:a=P.parent u
      · exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨old.1.2.1,old.2⟩,
          Prod.ext eq.symm rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h,eq⟩)
    have fee:=(card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    simpa only [X,Fintype.card_coe] using fee
  have upper := Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (2*q) rows)
    (Nat.mul_le_mul_left (q*q) cols)) A.contactSites.card
  calc
    q*(A.armMarks H j).card ≤ q*Fintype.card X+q*columns.card := by
      rw [←mul_add]; exact Nat.mul_le_mul_left _ small
    _ ≤ _ := Nat.add_le_add_right (bill.trans upper) _
    _ = _ := by change 2*q*_+q*q*columns.card+_+q*columns.card=2*q*_+q*(1+q)*columns.card+_; ring

/-- The coefficient on the original Greedy volume can be made as small as desired.
The Splay execution H supplies only the static preorder and input-tree geometry. -/
theorem armMarks_budget (S:A.StaticSchedule H) (k:Nat) (positive:0<k) :
    k*(∑j∈range (levels H),(A.armMarks H j).card) ≤
      2*k*(1+k)*n + 2*A.degreeOfDates (List.range n) := by
  have b:=SplayLossLift.parent_budget (levels H) H.dates A.contactSites.card k 1
    (fun j=>(A.armMarks H j).card)
    (fun j=>((layout H).roots.filter (fun u=>(layout H).level u=j)).card)
    (fun j _=>geometric_density H j) (by
      intro j _
      let q:=k*16^j
      have h:=level_tariff S j q (Nat.mul_pos positive (by positivity))
      have relax : 2*q*(∑l∈Ico (j+1) (levels H),(A.armMarks H l).card) ≤
          4*q*(∑l∈Ico (j+1) (levels H),(A.armMarks H l).card) := by gcongr; norm_num
      simp only [one_mul]
      exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right relax _) _))
  simpa only [one_mul,S.dates,A.contactSites_card] using b

end
end DequeTraversal.Trace
#print axioms DequeTraversal.Trace.armMarks_budget
