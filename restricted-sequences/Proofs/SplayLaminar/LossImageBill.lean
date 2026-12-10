import Mathlib.Tactic

/-! A finite invoice disambiguates a possibly coarser projection. -/
namespace SplayLossRuns
open Finset
noncomputable section
variable {S R B:Type*} [DecidableEq R] [DecidableEq B]
theorem image_bill (s:Finset S) (f:S→R) (bill:S→B) (pool:Finset B)
    (paid:∀i∈s,bill i∈pool)
    (decode:∀i∈s,∀j∈s,bill i=bill j → f i=f j) : (s.image f).card≤pool.card := by
  classical
  let witness (z : s.image f) : S := (mem_image.1 z.property).choose
  have spec (z : s.image f) : witness z∈s ∧ f (witness z)=z.val :=
    (mem_image.1 z.property).choose_spec
  rw [←Fintype.card_coe,←Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun z:s.image f => (⟨bill (witness z),paid _ (spec z).1⟩ : pool))
  intro z w eq
  apply Subtype.ext
  exact (spec z).2.symm.trans ((decode _ (spec z).1 _ (spec w).1 (congrArg Subtype.val eq)).trans (spec w).2)
end
end SplayLossRuns
