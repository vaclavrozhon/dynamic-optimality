module
public import Audits.TraversalDiagonalPrune
import all Solution.Ackermann
public import Solution.V3Bridge

/-! Relates the traversal pruning arithmetic to the exact inverse
hierarchy of MWYZ commit 2b2f071. This module uses Lean 4.35. -/
@[expose] public section
namespace DequeTraversal.DiagonalPrune.MWYZ
open SplayTree Solution.Ackermann

theorem alpha_pos (j n : Nat) : 1 ≤ alphaHierarchy j n := by
  cases n with
  | zero => rw [Solution.V3Bridge.alphaHierarchy_zero]
  | succ k => exact (alphaHierarchy_all_props j).1 _ (by omega)

theorem alpha_mono (j : Nat) {x y : Nat} (h : x ≤ y) :
    alphaHierarchy (j+1) x ≤ alphaHierarchy (j+1) y := by
  cases x with
  | zero => simpa [Solution.V3Bridge.alphaHierarchy_zero] using alpha_pos (j+1) y
  | succ k => exact (alphaHierarchy_all_props _).2.2.2 _ _ (by omega) h

theorem alpha_small (j x : Nat) (large : 4 < x) :
    alphaHierarchy (j+1) x < x := (alphaHierarchy_all_props _).2.1 x large

theorem alpha_next (j x : Nat) (large : 4 < x) :
    alphaHierarchy (j+2) x = alphaHierarchy (j+2) (alphaHierarchy (j+1) x) + 1 := by
  change starIterate (alphaHierarchy (j+1)) x =
    starIterate (alphaHierarchy (j+1)) (alphaHierarchy (j+1) x) + 1
  rw [starIterate.eq_1]
  simp only [Nat.not_le_of_gt large, ↓reduceIte, alpha_small j x large, ↓reduceDIte]
  omega

noncomputable def rows : Rows where
  row j := alphaHierarchy (j+1)
  mono := alpha_mono
  smaller := alpha_small
  positive _ x := alpha_pos _ x
  next := alpha_next

theorem at_diagonal (d : Nat) :
    rows.row (alphaOmega d - 1) d ≤ 2 := by
  cases d with
  | zero => simp [rows, Solution.V3Bridge.alphaHierarchy_zero]
  | succ q =>
    let n := q+1
    have np : 1 ≤ n := by omega
    obtain ⟨ap, gal⟩ := alphaOmega_pos_and_galois n np
    have tower := (gal (alphaOmega n) ap).1 le_rfl
    change alphaHierarchy (alphaOmega n-1+1) n ≤ 2
    rw [Nat.sub_add_cancel ap]
    exact ((alphaHierarchy_all_props _).2.2.1 2 n (by decide) np).2 tower

/-- The physical hypotheses are precisely the one-cut estimate and its
uniform α₁ sparse-fork seed. The factor is the actual MWYZ αω, including
the zero-fork convention. -/
theorem named_diagonal {T : Type} (P : Costs T) (C A : Nat) (cp : 1 ≤ C)
    (ap : 1 ≤ A) (price : 2 * P.price ≤ A)
    (small : ∀ x, P.forks x ≤ 4 → P.inc x ≤ A * P.size x)
    (start : ∀ x, P.inc x ≤ C * (P.size x + P.forks x * alphaHierarchy 1 (P.forks x)))
    (forks_le : ∀ x, P.forks x ≤ P.size x) (x : T) :
    P.inc x ≤ (3*C*A^(alphaOmega (P.forks x)-1))*P.size x :=
  diagonal P rows C A (uniform P rows C A cp ap price small start)
    (fun d => alphaOmega d-1) at_diagonal forks_le x

#print axioms named_diagonal
end DequeTraversal.DiagonalPrune.MWYZ
