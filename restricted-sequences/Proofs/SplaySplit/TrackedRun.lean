import SplaySplit.TrackedComponent

/-! A chronological forest of genuine Splay components carrying their
lineages. The erasure theorem preserves the exact ordinary rotation and
strict-record counts, including arbitrary component interleavings. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

inductive Run : Nat → List Component → Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (t : Nat) (F : List Component) : Run t F 0 0 0 0 0
  | split (t x : Nat) (c : Component) (l r : BinaryTree Nat) (F rest : List Component)
      (m rotations records losses first : Nat) (positive : 0 < t)
      (fresh : Date.Cold c.clock (t : Int) c.tree) (present : x ∈ c.tree)
      (result : splay c.tree x = .node x l r) (choose : F.Perm (c :: rest))
      (next : Run (t + 1)
        (c.cut false x t l r positive fresh present result ::
         c.cut true x t l r positive fresh present result :: rest)
        m rotations records losses first) :
      Run t F (m + 1) ((descend c.tree x).2.length + rotations)
        ((Date.marks c.clock c.tree x).card + records) ((c.lossHits x).card + losses)
        ((firstHits c.tree c.clock x).card + first)

namespace Run

theorem erase {t F m a z L first} (run : Run t F m a z L first) :
    TraversalReview.SplaySplit.Run t (F.map Component.erase) m a z := by
  induction run with
  | stop t F => exact .stop t (F.map Component.erase)
  | split t x c l r F rest m a z L first positive fresh present result choose next ih =>
    have pick : (F.map Component.erase).Perm ((c.tree, c.clock) :: rest.map Component.erase) :=
      choose.map Component.erase
    apply TraversalReview.SplaySplit.Run.split t x c.tree l r c.clock _ _ m a z pick present result
    simpa only [List.map_cons, Component.erase, Component.cut_tree, Component.cut_clock,
      Bool.false_eq_true, ite_false, ite_true] using ih

theorem mark_ledger {t F m a z L first} (run : Run t F m a z L first) :
    z ≤ first + 4 * m + L := by
  induction run with
  | stop => omega
  | split t x c l r F rest m a z L first positive fresh present result choose next ih =>
    have row := c.row_marks x t l r positive fresh present result
    omega

theorem first_ledger {t F m a z L first} (run : Run t F m a z L first) :
    first ≤ (F.map (fun c => (unseen c.tree c.clock).card)).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x c l r F rest m a z L first positive fresh present result choose next ih =>
    rw [(choose.map (fun c => (unseen c.tree c.clock).card)).sum_eq]
    simp only [List.map_cons, List.sum_cons, Component.cut_tree, Component.cut_clock,
      Bool.false_eq_true, ite_false, ite_true] at ih ⊢
    have row := first_split_stock (h := c.clock) c.bst present positive result
    omega

theorem requests_ledger {t F m a z L first} (run : Run t F m a z L first) :
    m ≤ (F.map (fun c => c.tree.num_nodes)).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x c l r F rest m a z L first positive fresh present result choose next ih =>
    rw [(choose.map (fun c => c.tree.num_nodes)).sum_eq]
    simp only [List.map_cons, List.sum_cons, Component.cut_tree,
      Bool.false_eq_true, ite_false, ite_true] at ih ⊢
    have sizes := congrArg BinaryTree.num_nodes result
    rw [num_nodes_splay] at sizes
    simp only [BinaryTree.num_nodes] at sizes
    omega

/-- Every actual visit is charged to the original population or to a
native losing recontact. The first-visit stock is shared by both daughters. -/
theorem volume (P : BinaryTree Nat) (bst : P.IsBST) {m a z L first : Nat}
    (run : Run 1 [Component.root P bst] m a z L first) :
    a + m ≤ 21 * P.num_nodes + 4 * L := by
  have native := run.erase
  have literal : TraversalReview.SplaySplit.Run 1 [(P, Date.initial P)] m a z := by
    simpa only [Component.root, Component.erase, Component.tree, Component.clock, DatedBranch.root,
      List.map_cons, List.map_nil] using native
  have rotations := TraversalReview.SplaySplit.rotations_by_strict_records P bst literal
  have marks := run.mark_ledger
  have firsts := run.first_ledger
  have requests := run.requests_ledger
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Component.root, Component.tree, Component.clock, DatedBranch.root] at firsts requests
  have initial := unseen_size P (Date.initial P)
  omega

end Run
end
end SplaySplit
#print axioms SplaySplit.Run.erase
#print axioms SplaySplit.Run.first_ledger
#print axioms SplaySplit.Run.volume
