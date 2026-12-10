import SplayLaminar.RetainedColorPool

/-! On an interval of actual dictionary ranks, removing all exterior landmarks
only shifts all color names by the same amount. Convexity is needed solely for
the retained landmarks, so the underlying dictionary may have gaps. -/
namespace SplayLaminar.Preorder.Execution
open Finset Classical
noncomputable section

def MarkConvex (A J : Finset Nat) : Prop :=
  ∀x∈J,∀y∈J,∀a∈A,x≤a→a≤y→a∈J

theorem interval_color_offset {A J : Finset Nat} (convex : MarkConvex A J) :
    ∃b:Nat,∀x∈J,color A x=b+color (A∩J) x := by
  by_cases ne:J.Nonempty
  · let z := J.min' ne
    let E := (A \ J).filter (·<z)
    refine ⟨2*E.card,?_⟩
    intro x xm
    have zm : z∈J := J.min'_mem ne
    have zx : z≤x := J.min'_le x xm
    let F := (A∩J).filter (·<x)
    have split : A.filter (·<x)=E∪F := by
      ext a
      simp only [E,F,mem_filter,mem_union,mem_sdiff,mem_inter]
      constructor
      · intro m
        by_cases aj : a∈J
        · exact .inr ⟨⟨m.1,aj⟩,m.2⟩
        · exact .inl ⟨⟨m.1,aj⟩,lt_of_not_ge (fun za=>aj (convex z zm x xm a m.1 za m.2.le))⟩
      · rintro (l|r)
        · exact ⟨l.1.1,l.2.trans_le zx⟩
        · exact ⟨r.1.1,r.2⟩
    have dis : Disjoint E F := by
      apply disjoint_left.2
      intro a ae af
      exact (mem_sdiff.1 (mem_filter.1 ae).1).2 (mem_inter.1 (mem_filter.1 af).1).2
    have amount : prior A x=E.card+prior (A∩J) x := by
      unfold prior
      rw [split,card_union_of_disjoint dis]
    have marked : x∈A∩J↔x∈A := by simp [xm]
    simp only [color,amount,marked]
    omega
  · exact ⟨0,fun x hit=>(ne ⟨x,hit⟩).elim⟩

theorem interval_color_eq {A J : Finset Nat} (convex : MarkConvex A J)
    {x y:Nat} (xm:x∈J) (ym:y∈J) :
    color A x=color A y ↔ color (A∩J) x=color (A∩J) y := by
  obtain ⟨b,shift⟩:=interval_color_offset convex
  rw [shift x xm,shift y ym,Nat.add_right_inj]

theorem interval_palette_card {A J X : Finset Nat} (convex : MarkConvex A J) (sub:X⊆J) :
    (X.image (color A)).card = (X.image (color (A∩J))).card := by
  obtain ⟨b,shift⟩ := interval_color_offset convex
  have eq : X.image (color A)=(X.image (color (A∩J))).image (b+·) := by
    rw [image_image]
    exact image_congr (fun x xm=>shift x (sub xm))
  rw [eq,card_image_of_injective]
  exact fun x y e=>Nat.add_left_cancel e

theorem interval_palette_le {A J : Finset Nat} (convex : MarkConvex A J) :
    (J.image (color A)).card ≤ 2*(A∩J).card+1 := by
  rw [interval_palette_card convex (Subset.rfl : J⊆J)]
  have sub : J.image (color (A∩J))⊆range (2*(A∩J).card+1) := by
    intro c cm
    obtain ⟨x,_,rfl⟩ := mem_image.1 cm
    exact mem_range.2 (color_live _ _)
  exact (card_le_card sub).trans_eq (card_range _)

#print axioms interval_color_offset
#print axioms interval_palette_le
end
end SplayLaminar.Preorder.Execution
