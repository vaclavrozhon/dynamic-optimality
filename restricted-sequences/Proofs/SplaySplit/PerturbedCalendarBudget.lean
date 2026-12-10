import SplaySplit.PerturbedCalendarRectangle
import SplayLaminar.LossLiftBudget

/-! The scalar sum of the actual split parent tables. The only physical
premise remaining here is the bracket for each level; the geometric
application supplies it from the native PieceBracket theorem. -/
namespace SplaySplit.Perturbed.Calendar
open Finset
noncomputable section
variable {n : Nat} {rows : Fin n → Row} (P : Calendar rows)

theorem higher_sum {levels : Nat} (bound : ∀ u ∈ P.roots, P.level u < levels) (j : Nat) :
    (P.higher j).card ≤ ∑ l ∈ Ico (j + 1) levels, (P.marks l).card := by
  apply card_biUnion_le.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro l member
  obtain ⟨inside, later⟩ := mem_filter.1 member
  obtain ⟨u, um, rfl⟩ := mem_image.1 inside
  exact mem_Ico.2 ⟨later, bound u um⟩

theorem marks_budget (co : P.Coordinates) (nest : P.Nested)
    (levels population k : Nat) (positive : 0 < k)
    (bound : ∀ u ∈ P.roots, P.level u < levels)
    (density : ∀ j < levels, 1024^j * (P.roots.filter (fun u => P.level u = j)).card ≤ population)
    (bracket : ∀ j < levels, P.Bracket j) :
    k * (∑ j ∈ range levels, (P.marks j).card) ≤
      2 * k * (1 + 2 * k) * population + 4 * (visitPoints rows).card := by
  let V := (visitPoints rows).card
  have scalar := SplayLossLift.parent_budget levels population (2 * V) k 2
    (fun j => (P.marks j).card) (fun j => (P.roots.filter (fun u => P.level u = j)).card) density
  suffices result : k * (∑ j ∈ range levels, (P.marks j).card) ≤
      2 * k * (1 + 2 * k) * population + 2 * (2 * V) by
    calc
      _ ≤ _ := result
      _ = _ := by dsimp only [V]; ring
  apply scalar
  intro j jh
  let q := k * 16^j
  have one := P.level_recurrence co nest j (bracket j jh) q
    (Nat.mul_pos positive (by positivity))
  calc
    q * (P.marks j).card ≤ 4 * q * (P.higher j).card +
        (2 * q * q + q) * (P.roots.filter (fun u => P.level u = j)).card + 2 * V := one
    _ ≤ 4 * q * (∑ l ∈ Ico (j + 1) levels, (P.marks l).card) +
        (2 * q * q + q) * (P.roots.filter (fun u => P.level u = j)).card + 2 * V :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.higher_sum bound j)) _) _
    _ = _ := by dsimp only [q]; ring

end
end SplaySplit.Perturbed.Calendar
#print axioms SplaySplit.Perturbed.Calendar.marks_budget
