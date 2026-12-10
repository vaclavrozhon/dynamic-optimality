import SplayLaminar.LossNamedSample
import SplayLaminar.GeometricPhysical

/-! A common static parent recurrence for a calendar with physical target names.
Its active cells have a true witness distinguishable by that target name. -/
namespace SplayLossSample
open Finset SplayLaminar.Preorder SplayLaminar.Preorder.Retained.Geometric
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
  have bound:=named_region fees row column name P.parent (H.dates+1) time key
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

end
end SplayLossSample
