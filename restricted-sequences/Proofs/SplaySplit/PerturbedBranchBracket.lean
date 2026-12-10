import SplaySplit.PerturbedBranchPhysical
import SplaySplit.PerturbedSubtreeBracket

/-! The physical two-tip bracket with original global dates. All three
specified rows belong to one actual anchor branch; unrelated rows can
interleave. The conclusion names a real winning global visit. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section
namespace BranchLog
variable {n : Nat} {rows : Fin n → Row} {anchor : Nat} (B : BranchLog rows anchor)

include B in
theorem bracket {a y b : Nat} {g d k : Fin n} (ay : a < y) (yb : y < b)
    (gsub : anchor ∈ (rows g).tree) (dsub : anchor ∈ (rows d).tree)
    (ksub : anchor ∈ (rows k).tree)
    (left : a ∈ (rows g).hits) (right : b ∈ (rows d).hits)
    (late : max g d < k) (seen : y ∈ (rows k).hits)
    (exterior : ∀ j : Fin n, max g d < j → j ≤ k → y ∈ (rows j).hits →
      (rows j).source < a ∨ b < (rows j).source) :
    ∃ i : Fin n, min g d ≤ i ∧ i ≤ max g d ∧ y ∈ (rows i).hits ∧
      y ∉ (rows i).packing.losses := by
  obtain ⟨G, gd⟩ := B.complete g gsub
  obtain ⟨D, dd⟩ := B.complete d dsub
  obtain ⟨K, kd⟩ := B.complete k ksub
  have gk : G < K := B.increasing.lt_iff_lt.1 (by
    rw [gd, kd]
    exact lt_of_le_of_lt (le_max_left ..) late)
  have dk : D < K := B.increasing.lt_iff_lt.1 (by
    rw [dd, kd]
    exact lt_of_le_of_lt (le_max_right ..) late)
  have tipsLeft := (B.seen G a).2 (by simpa only [gd] using left)
  have tipsRight := (B.seen D b).2 (by simpa only [dd] using right)
  have later := (B.seen K y).2 (by simpa only [kd] using seen)
  have outside : ∀ j : Fin B.length, max G D < j → j ≤ K → B.branch.Seen j y →
      B.branch.query j < a ∨ b < B.branch.query j := by
    intro j older before hit
    have lower : max g d < B.date j := by
      rw [←gd, ←dd]
      exact max_lt
        (B.increasing (lt_of_le_of_lt (le_max_left ..) older))
        (B.increasing (lt_of_le_of_lt (le_max_right ..) older))
    have upper : B.date j ≤ k := by rw [←kd]; exact B.increasing.monotone before
    have side := exterior (B.date j) lower upper ((B.seen j y).1 hit)
    simpa only [B.source_eq (i := j) rfl] using side
  obtain ⟨i, lower, upper, hit, win⟩ := subtree_bracket B.branch.tree B.branch.query B.branch.packing B.branch.path
    B.branch.bst B.branch.present B.branch.whole_step ay yb tipsLeft tipsRight
      (max_lt gk dk) later outside
  refine ⟨B.date i, ?_, ?_, (B.seen i y).1 hit, ?_⟩
  · have bound := B.increasing.monotone lower
    simpa only [B.increasing.monotone.map_min, gd, dd] using bound
  · have bound := B.increasing.monotone upper
    simpa only [B.increasing.monotone.map_max, gd, dd] using bound
  · intro loss
    exact win ((B.lost i y).2 loss)

end BranchLog
namespace CompletePlan

theorem global_bracket {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {anchor a y b : Nat} {g d k : Fin plan.rows.length} (has : anchor ∈ T)
    (ay : a < y) (yb : y < b)
    (gsub : anchor ∈ (plan.rows.get g).tree) (dsub : anchor ∈ (plan.rows.get d).tree)
    (ksub : anchor ∈ (plan.rows.get k).tree)
    (left : a ∈ (plan.rows.get g).hits) (right : b ∈ (plan.rows.get d).hits)
    (late : max g d < k) (seen : y ∈ (plan.rows.get k).hits)
    (exterior : ∀ j : Fin plan.rows.length, max g d < j → j ≤ k →
      y ∈ (plan.rows.get j).hits →
        (plan.rows.get j).source < a ∨ b < (plan.rows.get j).source) :
    ∃ i : Fin plan.rows.length, min g d ≤ i ∧ i ≤ max g d ∧
      y ∈ (plan.rows.get i).hits ∧
      y ∉ (plan.rows.get i).packing.losses := by
  obtain ⟨B⟩ := plan.branch_log bst has
  exact B.bracket ay yb gsub dsub ksub left right late seen exterior

end CompletePlan
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.CompletePlan.global_bracket
