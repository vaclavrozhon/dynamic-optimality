module
public import Challenge.MainDefinitions

/-! Statement of Tarjan's deque bound directly on the public MWYZ execution,
using only the author's published definitions of the four operations, the
validity predicate, and total rotation cost. -/
@[expose] public section
namespace TarjanDeque
open SplayTree

/-- The same positive constant works for all key orders, initial BSTs and
finite legal words of endpoint insertions and deletions. -/
def RotationBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [LinearOrder α] (n m : ℕ)
      (initial : BST α) (operations : Fin m → DequeOp α),
      initial.tree.num_nodes = n →
      ValidDequeSeq initial.tree operations →
      dequeSequenceCost initial.tree operations ≤ C * ((n : ℝ) + (m : ℝ))

/-- An equivalent quantification with the initial population read from the
input tree. Only the ordinary legality of the operation word is assumed. -/
def InputBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [LinearOrder α] (initial : BST α) {m : ℕ}
      (operations : Fin m → DequeOp α),
      ValidDequeSeq initial.tree operations →
      dequeSequenceCost initial.tree operations ≤
        C * ((initial.tree.num_nodes : ℝ) + (m : ℝ))

theorem target_iff : RotationBound ↔ InputBound := by
  constructor
  · rintro ⟨C,pos,proof⟩
    refine ⟨C,pos,?_⟩
    intro α inst init m ops legal
    exact proof init.tree.num_nodes m init ops rfl legal
  · rintro ⟨C,pos,proof⟩
    refine ⟨C,pos,?_⟩
    intro α inst n m init ops size legal
    exact size ▸ proof init ops legal

end TarjanDeque
