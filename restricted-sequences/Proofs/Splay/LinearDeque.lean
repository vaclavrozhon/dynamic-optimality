import Splay.NativeLinear
import Splay.LinearTransfer
import Splay.OrdinaryVisits

/-! The deque conjecture for ordinary bottom-up Splay. The constant is
uniform over all ordered key types, initial tree shapes and operation words.
The input definitions are those in the pinned MWYZ Challenge.MainDefinitions. -/

namespace DequeSplay
open SplayTree

theorem ordinary_deque_linear :
    ∃ C : ℝ, 0<C ∧ ∀ {α : Type} [LinearOrder α] (n m : Nat)
      (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes=n → ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤ C*((n : ℝ)+(m : ℝ)) :=
  RightCompiler.Pinned.linear_of_native Trace.native_linear

theorem ordinary_deque_visits_linear :
    ∃ C : ℝ, 0<C ∧ ∀ {α : Type} [LinearOrder α] (n m : Nat)
      (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes=n → ValidDequeSeq init.tree ops →
      (SplayOrdinary.pathVisits init.tree ops : ℝ) ≤ C*((n : ℝ)+(m : ℝ)) := by
  obtain ⟨C,pos,rot⟩ := ordinary_deque_linear
  refine ⟨C+1,by linarith,?_⟩
  intro α inst n m init ops size valid
  rw [SplayOrdinary.path_visits_eq init ops valid]
  nlinarith only [rot n m init ops size valid, Nat.cast_nonneg (α := ℝ) n]

end DequeSplay
