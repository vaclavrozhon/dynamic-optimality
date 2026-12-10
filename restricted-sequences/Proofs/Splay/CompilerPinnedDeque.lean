import Splay.CompilerPinnedArm
import Splay.CompilerPinnedCosts

/-! From every actual published mixed Splay deque execution to genuine
min-only chronological traces, with their literal pair cost and length. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.BSTProjections

theorem native_arm : NativeArmBound := fun asn=>arm (@lem_3_2_cascade_equiv) asn

theorem physical_deque_words {α : Type} [LinearOrder α] {m : Nat}
    (init : BST α) (ops : Fin m→DequeOp α) (valid : ValidDequeSeq init.tree ops) :
    ∃wl wr, NativeRun .nil wl .nil ∧ NativeRun .nil wr .nil ∧
      (∀x, Op.pushMax x∉wl) ∧ (∀x, Op.pushMax x∉wr) ∧
      wl.length≤29*popCount ops ∧ wr.length≤29*ejectCount ops ∧
      dequeSequenceCost init.tree ops ≤
        2*(nativeCost .nil wl : ℝ)+2*(nativeCost .nil wr : ℝ)+
          9*((init.tree.num_nodes : ℝ)+(m : ℝ)) :=
  two_words_of_arm native_arm init ops valid

theorem physical_deque_trace {α : Type} [LinearOrder α] {m : Nat}
    (init : BST α) (ops : Fin m→DequeOp α) (valid : ValidDequeSeq init.tree ops) :
    ∃H : Trace, (∀i<H.n,∀x,H.op i≠.pushMax x) ∧ H.n≤29*m ∧
      dequeSequenceCost init.tree ops ≤
        2*(H.cost : ℝ)+9*((init.tree.num_nodes : ℝ)+(m : ℝ)) :=
  trace_of_arm native_arm init ops valid

end DequeSplay.RightCompiler.Pinned
