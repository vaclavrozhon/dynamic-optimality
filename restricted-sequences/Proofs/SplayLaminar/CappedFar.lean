import SplayTraversal.FringeSpectrum
import SplayLaminar.FarReserve

/-! A cardinality cap for each color of the current physical far spine.
    Deleting a key in a color already below the cap pays one full unit;
    inserting a key charges at most one across all colors. -/
namespace SplayLaminar.Arm.Capped
open Finset SplayTraversal.Fringe SplayLaminar.Arm
noncomputable section

def mass (f : Nat → Nat) (C : Finset Nat) (K : Nat) (S : Finset Nat) : Nat :=
  ∑ c ∈ C, min K (fiber f c S).card

theorem start (f : Nat → Nat) (C : Finset Nat) (K : Nat) (S : Finset Nat) :
    mass f C K S ≤ C.card * K := by
  unfold mass
  calc
    _ ≤ ∑ _ ∈ C, K := sum_le_sum (fun _ _ => min_le_left ..)
    _ = _ := by simp

theorem weak {f : Nat → Nat} {C : Finset Nat} {K : Nat} {S T : Finset Nat} (sub : S ⊆ T) :
    mass f C K S ≤ mass f C K T := by
  apply sum_le_sum
  exact fun c _ => min_le_min_left _ (card_le_card (filter_subset_filter _ sub))

theorem insert_charge {f : Nat → Nat} {C : Finset Nat} {K : Nat} {S T E : Finset Nat}
    (sub : T ⊆ S ∪ E) : mass f C K T ≤ mass f C K S + E.card := by
  calc
    mass f C K T ≤ ∑ c ∈ C, (min K (fiber f c S).card + (fiber f c E).card) := by
      apply sum_le_sum
      intro c _
      have sh : fiber f c T ⊆ fiber f c S ∪ fiber f c E := by
        intro x h
        obtain ⟨xm,fx⟩ := mem_fiber.mp h
        rcases mem_union.mp (sub xm) with l|r
        · exact mem_union_left _ (mem_fiber.mpr ⟨l,fx⟩)
        · exact mem_union_right _ (mem_fiber.mpr ⟨r,fx⟩)
      have := (card_le_card sh).trans (card_union_le ..)
      omega
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_left (sparse_fibers f C E) _

theorem thin_drop {f : Nat → Nat} {C : Finset Nat} {K : Nat} {S T D : Finset Nat}
    (sub : T ⊆ S \ D) (take : D ⊆ S) (covered : ∀ x ∈ D, f x ∈ C)
    (thin : ∀ x ∈ D, (fiber f (f x) S).card ≤ K) :
    D.card + mass f C K T ≤ mass f C K S := by
  have count : D.card = ∑ c ∈ C, (fiber f c D).card :=
    card_eq_sum_card_fiberwise covered
  rw [count, mass, mass, ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  have sh : fiber f c T ⊆ fiber f c S \ fiber f c D := by
    intro x h
    obtain ⟨xt,fx⟩ := mem_fiber.mp h
    obtain ⟨xs,nd⟩ := mem_sdiff.mp (sub xt)
    exact mem_sdiff.mpr ⟨mem_fiber.mpr ⟨xs,fx⟩,fun d => nd (mem_fiber.mp d).1⟩
  have inc : fiber f c D ⊆ fiber f c S := filter_subset_filter _ take
  have hdis := card_le_card sh
  have split := card_sdiff_add_card_eq_card inc
  by_cases ne : (fiber f c D).Nonempty
  · obtain ⟨x,xh⟩ := ne
    obtain ⟨xd,fx⟩ := mem_fiber.mp xh
    have lim := thin x xd
    rw [fx] at lim
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.zero_add]
    exact min_le_min_left _ (card_le_card (sh.trans sdiff_subset))

theorem thin_drop_with_ends {f : Nat → Nat} {C : Finset Nat} {K : Nat} {S T D E : Finset Nat}
    (sub : T ⊆ (S \ D) ∪ E) (take : D ⊆ S) (covered : ∀ x ∈ D, f x ∈ C)
    (thin : ∀ x ∈ D, (fiber f (f x) S).card ≤ K) :
    D.card + mass f C K T ≤ mass f C K S + E.card := by
  have ins := insert_charge (f:=f) (C:=C) (K:=K) sub
  have gone := thin_drop (T:=S \ D) (Subset.rfl) take covered thin
  omega

end
end SplayLaminar.Arm.Capped

#print axioms SplayLaminar.Arm.Capped.thin_drop_with_ends
