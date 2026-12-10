import Splay.CompilerPinnedDual
import Splay.NativeCosts
import Solution.BSTProjections
import Solution.KeyAssignmentSpine

/-! Apply the exact same native compiler to both geometric ranges of the
published three-way assignment. The normalized words use no maximum births. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree
open Solution.EmptyingMod1.EmptyingSimInternal
open Solution.KeyAssignmentSpine Solution.BSTProjections

abbrev NativeArmBound : Prop :=
  ∀ {α : Type} [LinearOrder α] {m : Nat} {init : BST α} {ops : Fin m → DequeOp α}
    (asn : ThreeWayKeyAssignment init ops),
    ∃w, NativeRun .nil w .nil ∧ w.length≤29*popCount ops ∧
      asn.cPopU≤nativeCost .nil w ∧ ∀x, Op.pushMax x∉w

theorem two_words_of_arm (arm : NativeArmBound) {α : Type} [LinearOrder α]
    {m : Nat} (init : BST α) (ops : Fin m→DequeOp α)
    (valid : ValidDequeSeq init.tree ops) :
    ∃wl wr, NativeRun .nil wl .nil ∧ NativeRun .nil wr .nil ∧
      (∀x, Op.pushMax x∉wl) ∧ (∀x, Op.pushMax x∉wr) ∧
      wl.length≤29*popCount ops ∧ wr.length≤29*ejectCount ops ∧
      dequeSequenceCost init.tree ops ≤
        2*(nativeCost .nil wl : ℝ)+2*(nativeCost .nil wr : ℝ)+
          9*((init.tree.num_nodes : ℝ)+(m : ℝ)) := by
  obtain ⟨asn,_⟩ := lem_3_3_nested_keys init ops valid
  obtain ⟨wl,runL,lenL,paidL,minL⟩ := arm asn
  obtain ⟨mirrored,opsR,asnR,_,countR,paidR⟩ := PinnedDual.assignment init ops asn valid
  obtain ⟨wr,runR,lenR,feeR,minR⟩ := arm asnR
  rw [countR] at lenR
  rw [paidR] at feeR
  have done := (lem_3_4_spine_accounting
    (@lem_3_1_bst_projection) (@lem_3_2_cascade_equiv)
    init.tree.num_nodes m init ops rfl valid asn).1
  have hl : (asn.cPopU : ℝ)≤(nativeCost .nil wl : ℝ) := by exact_mod_cast paidL
  have hr : (asn.cEjectW : ℝ)≤(nativeCost .nil wr : ℝ) := by exact_mod_cast feeR
  exact ⟨wl,wr,runL,runR,minL,minR,lenL,lenR,by linarith⟩

theorem normalized_trace_no_max {w : List Op} (run : NativeRun .nil w .nil)
    (onlyMin : ∀x,Op.pushMax x∉w) :
    ∀i<(DeathClock.lift run).n,∀x,(DeathClock.lift run).op i≠.pushMax x := by
  intro i v x
  rw [DeathClock.lift_word run v]
  have hmem : w[i]∈w := List.getElem_mem (by exact v)
  generalize w[i]=op at hmem ⊢
  cases op with
  | pushMax y => exact False.elim (onlyMin y hmem)
  | push | pop | shift => simp [Op.rename]

theorem trace_of_arm (arm : NativeArmBound) {α : Type} [LinearOrder α]
    {m : Nat} (init : BST α) (ops : Fin m→DequeOp α)
    (valid : ValidDequeSeq init.tree ops) :
    ∃ (H : Trace), (∀i<H.n,∀x,H.op i≠.pushMax x) ∧ H.n≤29*m ∧
      dequeSequenceCost init.tree ops ≤
        2*(H.cost : ℝ)+9*((init.tree.num_nodes : ℝ)+(m : ℝ)) := by
  obtain ⟨wl,wr,runL,runR,minL,minR,lenL,lenR,bound⟩ := two_words_of_arm arm init ops valid
  have run := runL.append runR
  have min : ∀x,Op.pushMax x∉wl++wr := fun x m => (List.mem_append.mp m).elim (minL x) (minR x)
  refine ⟨DeathClock.lift run,normalized_trace_no_max run min,?_,?_⟩
  · have := popCount_add_ejectCount_le ops
    rw [DeathClock.lift_length,List.length_append]
    omega
  · rw [DeathClock.lift_cost,runL.cost_append,Nat.cast_add]
    linarith

end DequeSplay.RightCompiler.Pinned
