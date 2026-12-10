import SplayTraversal.PostorderPartition
import Mathlib.Data.Finset.Sort

/-! Only the queried keys are ranked. The search tree and every date keep
    their original physical meaning throughout this change of coordinates. -/
namespace SplayTraversal.Physical.Postorder
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {w v : Fin n → Nat}

/-- The embedding is defined even for the empty request word. -/
theorem rank_schedule (inj : Function.Injective w) (av : Avoid312 w) :
    ∃ (v : Fin n → Nat) (S : Schedule v) (ρ : Fin n → Nat), StrictMono ρ ∧
      (∀ i, ρ ⟨v i, S.bounded i⟩ = w i) ∧ (∀ i j, w i < w j ↔ v i < v j) := by
  let A : Finset Nat := univ.image w
  have size : A.card = n := by simpa [A] using card_image_of_injective univ inj
  let iso := A.orderIsoOfFin size
  let member (i : Fin n) : A := ⟨w i, mem_image_of_mem _ (mem_univ i)⟩
  let rank (i : Fin n) := iso.symm (member i)
  let v (i : Fin n) := (rank i).val
  let ρ (a : Fin n) := (iso a).val
  have mono : StrictMono ρ := fun _ _ lt => iso.strictMono lt
  have same (i : Fin n) : ρ (rank i) = w i := congrArg Subtype.val (iso.apply_symm_apply (member i))
  have order (i j : Fin n) : w i < w j ↔ v i < v j := by
    rw [← same i, ← same j]
    exact mono.lt_iff_lt
  have bounded (i : Fin n) : v i < n := (rank i).isLt
  have onto (x : Nat) (hx : x < n) : ∃ i, v i = x := by
    let p : Fin n := ⟨x,hx⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp (iso p).property
    have eq : member i = iso p := Subtype.ext hi
    exact ⟨i, congrArg Fin.val ((congrArg iso.symm eq).trans (iso.symm_apply_apply p))⟩
  have injective : Function.Injective v := by
    intro i j eq
    exact inj (le_antisymm (le_of_not_gt (fun lt => (order j i).mp lt |>.ne (Eq.symm eq)))
      (le_of_not_gt (fun lt => (order i j).mp lt |>.ne eq)))
  refine ⟨v, ⟨bounded, onto, injective, ?_⟩, ρ, mono, same, order⟩
  intro i j k ij jk lk ki
  exact av i j k ij jk ((order j k).mpr lk) ((order k i).mpr ki)

/-- Across distinct record dates, a physical touched key belongs to at
    most one batch even when the dictionary has unrequested keys. -/
theorem physical_band_sum (actual : Fin n → Nat) (V : Finset Nat) (D : Finset (Fin n)) :
    (∑ r ∈ D, (V.filter (fun y => low actual r ≤ y ∧ y ≤ actual r)).card) ≤ V.card := by
  let B (r : Fin n) := V.filter (fun y => low actual r ≤ y ∧ y ≤ actual r)
  have disj {r s : Fin n} (rs : r < s) : Disjoint (B r) (B s) := by
    rw [Finset.disjoint_left]
    intro y yr ys
    have le := (mem_filter.mp yr).2.2
    have ge := (mem_filter.mp ys).2.1
    have lt := earlier_low (w := actual) rs
    omega
  have pair : (D : Set (Fin n)).PairwiseDisjoint B := by
    intro r _ s _ ne
    rcases lt_or_gt_of_ne ne with rs | sr
    · exact disj rs
    · exact (disj sr).symm
  change (∑ r ∈ D, (B r).card) ≤ V.card
  rw [← card_biUnion pair]
  apply card_le_card
  intro y hy
  obtain ⟨r, _, yr⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp yr).1

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.rank_schedule
#print axioms SplayTraversal.Physical.Postorder.physical_band_sum
