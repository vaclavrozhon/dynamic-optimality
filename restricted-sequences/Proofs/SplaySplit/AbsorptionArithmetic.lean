import Mathlib

/-! The final scalar absorption, independent of every tree model.
The two calendar inequalities are hypotheses, not established here. -/
namespace SplaySplit

theorem absorb_budgets {N V L K J D : Nat}
    (native : V ≤ 21 * N + 4 * L)
    (fine : 96 * K ≤ D * N + V)
    (raw : 16 * L ≤ 16 * N + 96 * K + 1024 * J + V)
    (parents : 4096 * J ≤ (8192 * 8193) * N + 4 * V) :
    V ≤ (100 + D + 2048 * 8193) * N := by
  have first : 3 * V ≤ 100 * N + 96 * K + 1024 * J := by
    linarith only [native, raw]
  have quarter : 1024 * J ≤ (2048 * 8193) * N + V := by
    linarith only [parents]
  have sum : 3 * V ≤ 100 * N + (D * N + V) + ((2048 * 8193) * N + V) :=
    first.trans (Nat.add_le_add (Nat.add_le_add_left fine _) quarter)
  have cancel : V + 2 * V ≤ (100 + D + 2048 * 8193) * N + 2 * V := by
    calc
      _ = 3 * V := by ring
      _ ≤ _ := sum
      _ = _ := by ring
  exact Nat.le_of_add_le_add_right cancel

end SplaySplit
#print axioms SplaySplit.absorb_budgets
