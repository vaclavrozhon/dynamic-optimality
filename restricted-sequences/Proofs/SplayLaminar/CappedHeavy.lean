import SplayLaminar.CappedFar

/-! Only one thick color of a genuine sorted prefix can be partially seen. -/
namespace SplayLaminar.Arm.Capped
open Finset SplayTraversal.Fringe Classical
noncomputable section

def heavy (f : Nat → Nat) (K : Nat) (S X : Finset Nat) :=
  (X.image f).filter (fun c => K < (fiber f c S).card)

theorem heavy_prefix (f : Nat → Nat) (K : Nat) (S X : Finset Nat)
    (sortedCut : ∀ a ∈ X, ∀ b ∈ S \ X, f a ≤ f b) :
    (K+1)*(heavy f K S X).card ≤ X.card + (K+1)*(if X=∅ then 0 else 1) := by
  classical
  by_cases empty : X=∅
  · simp [heavy,empty]
  rw [ite_eq_right empty, Nat.mul_one]
  let A := heavy f K S X
  let F := A.filter (fun c => fiber f c S ⊆ X)
  let E := A \ F
  have fringe (c) (cm : c ∈ E) : ∃ a ∈ X, ∃ b ∈ S \ X, f a=c ∧ f b=c := by
    obtain ⟨ca,cn⟩ := mem_sdiff.mp cm
    obtain ⟨a,ax,fa⟩ := mem_image.mp (mem_filter.mp ca).1
    have no : ¬fiber f c S ⊆ X := fun yes => cn (mem_filter.mpr ⟨ca,yes⟩)
    obtain ⟨b,bc,bx⟩ := not_subset.mp no
    obtain ⟨bs,fb⟩ := mem_fiber.mp bc
    exact ⟨a,ax,b,mem_sdiff.mpr ⟨bs,bx⟩,fa,fb⟩
  have one : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro c cm d dm
    obtain ⟨a,ax,b,bs,fa,fb⟩ := fringe c cm
    obtain ⟨u,ux,v,vs,fu,fv⟩ := fringe d dm
    have l := sortedCut a ax v vs
    have r := sortedCut u ux b bs
    omega
  have full : F.card*(K+1) ≤ X.card := by
    calc
      _ = ∑ _ ∈ F, (K+1) := by simp
      _ ≤ ∑ c ∈ F, (fiber f c X).card := by
        apply sum_le_sum
        intro c cm
        obtain ⟨ca,co⟩ := mem_filter.mp cm
        have many := (mem_filter.mp ca).2
        have sub : fiber f c S ⊆ fiber f c X := by
          intro y ym
          exact mem_fiber.mpr ⟨co ym,(mem_fiber.mp ym).2⟩
        exact (Nat.succ_le_of_lt many).trans (card_le_card sub)
      _ ≤ _ := sparse_fibers f F X
  have size : E.card+F.card=A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have h : A.card ≤ F.card+1 := by omega
  calc
    _ ≤ (K+1)*(F.card+1) := Nat.mul_le_mul_left _ h
    _ = F.card*(K+1)+(K+1) := by ring
    _ ≤ _ := Nat.add_le_add_right full _

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.heavy_prefix
