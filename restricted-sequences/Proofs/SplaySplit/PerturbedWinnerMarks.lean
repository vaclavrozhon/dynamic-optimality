import SplaySplit.PerturbedContacts
import SplayTraversal.LossClock

/-! At most four strict marks in a split row can be recontacts of
preceding winning frames in the actual optional-single plans. Dates may be arbitrary original global dates;
they need not be consecutive along this ancestral branch. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def walls (j : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => i < j ∧ (H.WallBelow i j ∨ H.WallAbove i j))

theorem two_walls (j : Fin n) : (H.walls j).card ≤ 2 := by
  let lo := univ.filter (fun i : Fin n => i < j ∧ H.WallBelow i j)
  let hi := univ.filter (fun i : Fin n => i < j ∧ H.WallAbove i j)
  have lc : lo.card ≤ 1 := by
    apply card_le_one.2
    intro i im k km
    obtain ⟨ij, below, wall⟩ := (mem_filter.1 im).2
    obtain ⟨kj, lower, boundary⟩ := (mem_filter.1 km).2
    apply H.injective
    rcases lt_trichotomy (H.query i) (H.query k) with less | same | more
    · exact (wall k kj less lower).elim
    · exact same
    · exact (boundary i ij more below).elim
  have hc : hi.card ≤ 1 := by
    apply card_le_one.2
    intro i im k km
    obtain ⟨ij, above, wall⟩ := (mem_filter.1 im).2
    obtain ⟨kj, higher, boundary⟩ := (mem_filter.1 km).2
    apply H.injective
    rcases lt_trichotomy (H.query i) (H.query k) with less | same | more
    · exact (boundary i ij above less).elim
    · exact same
    · exact (wall k kj higher more).elim
  have sub : H.walls j ⊆ lo ∪ hi := by
    intro i im
    obtain ⟨_, ij, which⟩ := mem_filter.1 im
    rcases which with lower | upper
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ij, lower⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ij, upper⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

def winnerMarks (h : Date.Height) (date : Fin n → Int) (j : Fin n) : Finset Nat :=
  (Date.marks h (H.tree j.castSucc) (H.query j)).filter (fun y =>
    ∃ i : Fin n, H.Contact i j y ∧ ¬H.Lost i y ∧ h y = date i)

theorem four_winner_marks (h : Date.Height) (date : Fin n → Int) (j : Fin n) :
    (H.winnerMarks h date j).card ≤ 4 := by
  let code := Date.rayCode h (H.query j)
  let times := (H.walls j).image date
  let box := times ×ˢ (univ : Finset Bool)
  have inject : Set.InjOn code (H.winnerMarks h date j : Set Nat) := by
    intro y ym z zm same
    have ys : Date.Strict h (H.tree j.castSucc) (H.query j) y := (mem_filter.1 (mem_filter.1 ym).1).2
    have zs : Date.Strict h (H.tree j.castSucc) (H.query j) z := (mem_filter.1 (mem_filter.1 zm).1).2
    have dates := congrArg Prod.fst same
    change h y = h z at dates
    have dirs := congrArg Prod.snd same
    have side : y < H.query j ↔ z < H.query j := by simpa [code, Date.rayCode] using dirs
    by_contra different
    by_cases inside : min (H.query j) y ≤ z ∧ z ≤ max (H.query j) y
    · have impossible := ys.2 z zs.1 (Ne.symm different) inside.1 inside.2
      omega
    · have impossible := zs.2 y ys.1 different (by omega) (by omega)
      omega
  have maps : ∀ y ∈ H.winnerMarks h date j, code y ∈ box := by
    intro y ym
    obtain ⟨_, i, next, won, stamp⟩ := mem_filter.1 ym
    have wall : i ∈ H.walls j := mem_filter.2 ⟨mem_univ _, next.lt, next.winner_wall won⟩
    exact mem_product.2 ⟨mem_image.2 ⟨i, wall, stamp.symm⟩, mem_univ _⟩
  have bill := card_le_card_of_injOn code maps inject
  have small : times.card ≤ 2 := card_image_le.trans (H.two_walls j)
  simpa only [box, card_product, card_univ, Fintype.card_bool] using
    bill.trans (show box.card ≤ 4 from by simp [box]; omega)

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.two_walls
#print axioms SplaySplit.Perturbed.BranchTrace.four_winner_marks
