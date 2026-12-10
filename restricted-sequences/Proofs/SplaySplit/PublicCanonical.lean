import TraversalPublic.SplitSpecification
import SplaySplit.Linear

/-! The independent clock-free split specification admits exactly the
recursive physical bills used by the native proof. Both children and
all arbitrary chronological interleavings are preserved. -/
namespace TraversalReview
open BinaryTree SplayTree
namespace OrdinarySplitRun

private inductive Pending : List (BinaryTree Nat) → Nat → Nat → Prop where
  | nil : Pending [] 0 0
  | cons {T Q : BinaryTree Nat} {rest : List (BinaryTree Nat)} {m₁ m₂ a₁ a₂ : Nat}
      (head : SplaySplit.TreeBill T Q m₁ a₁) (tail : Pending rest m₂ a₂) :
      Pending (T :: rest) (m₁ + m₂) (a₁ + a₂)

private theorem Pending.reorder {forest other : List (BinaryTree Nat)} (perm : forest.Perm other) :
    ∀ {m a}, Pending forest m a → Pending other m a := by
  induction perm with
  | nil => exact fun p => p
  | cons T _ ih =>
    intro m a p
    cases p with
    | cons head tail => exact .cons head (ih tail)
  | swap T U rest =>
    intro m a p
    cases p with
    | cons head tail =>
      cases tail with
      | cons second later => simpa [Nat.add_left_comm, Nat.add_assoc] using
          (Pending.cons second (Pending.cons head later))
  | trans _ _ ih jh => exact fun p => jh (ih p)

private theorem stopped (forest : List (BinaryTree Nat)) : Pending forest 0 0 := by
  induction forest with
  | nil => exact .nil
  | cons T rest ih => exact .cons (.stop T) ih

private theorem pending {forest : List (BinaryTree Nat)} {m a : Nat}
    (run : OrdinarySplitRun forest m a) : Pending forest m a := by
  induction run with
  | stop forest => exact stopped forest
  | split choose present result next ih =>
    apply Pending.reorder choose.symm
    cases ih with
    | cons left rest =>
      cases rest with
      | cons right unchanged =>
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Pending.cons (.cut present result left right) unchanged)

theorem canonical {T : BinaryTree Nat} {m a : Nat} (run : OrdinarySplitRun [T] m a) :
    ∃ Q, SplaySplit.TreeBill T Q m a := by
  cases pending run with
  | cons head tail =>
    cases tail
    simp only [Nat.add_zero]
    exact ⟨_, head⟩

end OrdinarySplitRun

theorem ordinary_split_nat : ∃ C : Nat, 0 < C ∧ ∀ (T : BinaryTree Nat),
    T.IsBST → ∀ {m a : Nat}, OrdinarySplitRun [T] m a → a + m ≤ C * T.num_nodes := by
  obtain ⟨C, positive, full⟩ := _root_.SplaySplit.CompletePlan.visits_linear
  refine ⟨C, positive, ?_⟩
  intro T bst m a run
  obtain ⟨Q, bill⟩ := run.canonical
  obtain ⟨plan, cost⟩ := _root_.SplaySplit.treeBill_complete bill
  have volume := plan.visits bst
  rw [cost] at volume
  calc
    a + m ≤ a + T.num_nodes := Nat.add_le_add_left (_root_.SplaySplit.treeBill_count bill) a
    _ = plan.visitVolume := volume.symm
    _ ≤ _ := full plan bst

end TraversalReview
#print axioms TraversalReview.OrdinarySplitRun.canonical
#print axioms TraversalReview.ordinary_split_nat
