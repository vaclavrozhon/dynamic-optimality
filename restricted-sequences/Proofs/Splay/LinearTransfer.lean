import Splay.CompilerPinnedDeque

/-! Transfer a single uniform bound on the true one-sided pairing cost to
the original four operations on the prescribed BST. The constant in the
conclusion is chosen before both the key type and the input execution. -/

namespace DequeSplay.RightCompiler.Pinned
open SplayTree

theorem linear_by_deletions {C : Nat} (native : ∀ H : Trace, H.cost ≤ C*H.n)
    {α : Type} [LinearOrder α] {m : Nat} (init : BST α) (ops : Fin m → DequeOp α)
    (valid : ValidDequeSeq init.tree ops) :
    dequeSequenceCost init.tree ops ≤ 9*((init.tree.num_nodes : ℝ)+(m : ℝ)) +
      (58*(C : ℝ))*((popCount ops : ℝ)+(ejectCount ops : ℝ)) := by
  obtain ⟨wl,wr,rl,rr,_,_,ll,lr,account⟩ := physical_deque_words init ops valid
  have word (w : List Op) (run : NativeRun .nil w .nil) :
      nativeCost .nil w ≤ C*w.length := by
    have fee := native (DeathClock.lift run)
    rwa [DeathClock.lift_cost,DeathClock.lift_length] at fee
  have pl : (nativeCost .nil wl : ℝ) ≤ (C : ℝ)*(29*(popCount ops : ℝ)) := by
    exact_mod_cast (word _ rl).trans (Nat.mul_le_mul_left C ll)
  have pr : (nativeCost .nil wr : ℝ) ≤ (C : ℝ)*(29*(ejectCount ops : ℝ)) := by
    exact_mod_cast (word _ rr).trans (Nat.mul_le_mul_left C lr)
  linarith

/-- Tarjan's quantifier order for all legal words, with a single positive
real constant for every key order, initial BST, population and word length. -/
theorem linear_of_native
    (native : ∃ C : Nat, ∀ H : Trace, H.cost ≤ C*H.n) :
    ∃ C : ℝ, 0<C ∧ ∀ {α : Type} [LinearOrder α] (n m : Nat)
      (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes=n → ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤ C*((n : ℝ)+(m : ℝ)) := by
  obtain ⟨C,bound⟩ := native
  refine ⟨9+58*(C : ℝ),by positivity,?_⟩
  intro α inst n m init ops nodes valid
  have fee := linear_by_deletions bound init ops valid
  rw [nodes] at fee
  have count : (popCount ops : ℝ)+(ejectCount ops : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Solution.EmptyingMod1.EmptyingSimInternal.popCount_add_ejectCount_le ops
  have total : (popCount ops : ℝ)+(ejectCount ops : ℝ) ≤ (n : ℝ)+(m : ℝ) :=
    count.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [mul_le_mul_of_nonneg_left total (by positivity : (0 : ℝ) ≤ 58*(C : ℝ))]

end DequeSplay.RightCompiler.Pinned
