import SplayLaminar.FullExpansion
import SplayLaminar.SummableLinear
/-! Uniform ordinary Splay traversal estimates with native bottom-up
rotations and one additional visit per search. All constants precede
the choice of either original BST. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary Finset Classical Solution.Ackermann
noncomputable section

theorem ordinary_traversal : ∃B : Nat,∀H : Execution,
    splay.sequence_cost H.initial H.word+H.dates ≤
      (2^(B*alpha0 (2*H.allForks.card+1))*H.dates : Nat) := by
  obtain ⟨C,cap⟩ := ArmWord.summable
  exact ⟨2*expansionExponent C+63,fun H=>H.full_from_summable cap⟩

theorem ordinary_retained : ∃A : Nat,∀(H : Execution) (R : Finset Nat),H.Closed R → ∀j,
    H.visitVolume R ≤ 2^(A+1)*H.dates+2^(2*(A+BaseExponent 5 j+4))*((H.rowsOf R).card+
      H.historical (H.rowsOf R)+((H.forkNames R).card+1)*SplayLaminar.row j (2*(H.forkNames R).card+1)) := by
  obtain ⟨C,cap⟩:=ArmWord.summable
  exact ⟨expansionExponent C,fun H _ closed=>H.retained_from_summable cap closed⟩

#print axioms ordinary_traversal
#print axioms ordinary_retained
end
end SplayLaminar.Preorder.Execution
