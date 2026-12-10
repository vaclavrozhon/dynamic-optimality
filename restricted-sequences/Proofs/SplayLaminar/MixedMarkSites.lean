import SplayLaminar.MixedProjected

/-! A physical loss interval at a piece entry has one target name.
Immediate parent pairs are the only cells with no physical witness. -/
namespace SplayLaminar.Mixed.Execution.LossLayout
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H : Execution} (P : LossLayout H)

def strong (j : Nat) := (P.marks j).filter fun x => x.1 ≠ P.parent x.2
abbrev Site (j : Nat) := ↥(P.strong j)

def witness {j : Nat} (x : P.Site j) : P.Crossing x.val.1 x.val.2 :=
  let h := mem_filter.mp x.property
  (((P.mem_marks.mp h.1).1.2.2).resolve_left h.2).some

variable {P}
theorem Site.info {j : Nat} (x : P.Site j) :
    x.val.1∈P.roots ∧ x.val.2∈P.roots ∧ P.level x.val.2=j := by
  have h := P.mem_marks.mp (mem_filter.mp x.property).1
  exact ⟨h.1.1,h.1.2.1,h.2⟩

theorem Site.name_injective {j : Nat} (co : P.Coordinates) :
    Function.Injective (fun x : P.Site j => (P.witness x).target) := by
  intro x y eq
  change (P.witness x).target = (P.witness y).target at eq
  have col := co.separate x.info.2.1 y.info.2.1 (x.info.2.2.trans y.info.2.2.symm)
    (P.witness x).member (eq ▸ (P.witness y).member)
  have same := (P.witness x).same_target (P.witness y) eq (congrArg (fun u=>P.cut (P.parent u)) col)
  exact Subtype.ext (Prod.ext same.2.2 col)

theorem Site.advance {j : Nat} (nest : P.Nested) (x : P.Site j) :
    j<P.level (P.parent x.val.2) ∧ (x.val.1,P.parent x.val.2)∈P.marks (P.level (P.parent x.val.2)) := by
  have h := mem_filter.mp x.property
  obtain ⟨pair,up⟩ := promote nest (P.mem_marks.mp h.1).1 h.2
  exact ⟨lt_of_eq_of_lt x.info.2.2.symm up,P.mem_marks.mpr ⟨pair,rfl⟩⟩

theorem baseline (j : Nat) : (P.marks j).card ≤ Fintype.card (P.Site j) +
    (P.roots.filter (fun u => P.level u=j)).card := by
  let small := P.roots.filter fun u=>P.level u=j
  let trivial := small.image (fun u => (P.parent u,u))
  have sub : P.marks j ⊆ P.strong j ∪ trivial := by
    rintro ⟨a,u⟩ hm
    by_cases eq : a=P.parent u
    · exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr
        ⟨(P.mem_marks.mp hm).1.2.1,(P.mem_marks.mp hm).2⟩,Prod.ext eq.symm rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,eq⟩)
  simpa [Site] using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end
end SplayLaminar.Mixed.Execution.LossLayout
