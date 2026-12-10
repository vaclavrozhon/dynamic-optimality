import SplaySplit.PerturbedTrackedComponent

/-! A chronological perturbed split forest with literal last-loss flags.
Lineage erasure preserves every operational count. First contacts share
one population stock across both actual daughters. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

inductive TrackedRun : Nat → List TrackedComponent → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (t : Nat) (F : List TrackedComponent) : TrackedRun t F 0 0 0 0 0 0
  | split (t x : Nat) (c : TrackedComponent) (p : Packing Nat) (l r : BinaryTree Nat)
      (F rest : List TrackedComponent) (m rotations records extra losses first : Nat)
      (positive : 0 < t) (fresh : Date.Cold c.clock (t : Int) c.tree) (present : x ∈ c.tree)
      (path : p.frames = (descend c.tree x).2) (result : p.finish c.tree x = .node x l r)
      (choose : F.Perm (c :: rest))
      (next : TrackedRun (t+1)
        (c.cut false x t p l r positive fresh present path result ::
         c.cut true x t p l r positive fresh present path result :: rest)
        m rotations records extra losses first) :
      TrackedRun t F (m+1) (p.frames.length+rotations)
        ((Date.marks c.clock c.tree x).card+records) (p.extra+extra)
        ((c.lossHits x).card+losses) ((firstHits c.tree c.clock x).card+first)

namespace TrackedRun

theorem erase {t F m a z R L first} (run : TrackedRun t F m a z R L first) :
    Run t (F.map TrackedComponent.erase) m a z R := by
  induction run with
  | stop t F => exact .stop t (F.map TrackedComponent.erase)
  | split t x c p l r F rest m a z R L first positive fresh present path result choose next ih =>
    have pick : (F.map TrackedComponent.erase).Perm ((c.tree,c.clock) :: rest.map TrackedComponent.erase) :=
      choose.map TrackedComponent.erase
    apply Run.split t x c.tree l r c.clock p _ _ m a z R pick present path result
    simpa only [List.map_cons,TrackedComponent.erase,TrackedComponent.cut_tree,TrackedComponent.cut_clock,
      Bool.false_eq_true,ite_false,ite_true] using ih

theorem mark_ledger {t F m a z R L first} (run : TrackedRun t F m a z R L first) :
    z ≤ first + 4*m + L := by
  induction run with
  | stop => omega
  | split t x c p l r F rest m a z R L first positive fresh present path result choose next ih =>
    have row := c.row_marks x t p l r positive fresh present path result
    omega

theorem first_ledger {t F m a z R L first} (run : TrackedRun t F m a z R L first) :
    first ≤ (F.map (fun c => (unseen c.tree c.clock).card)).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x c p l r F rest m a z R L first positive fresh present path result choose next ih =>
    rw [(choose.map (fun c => (unseen c.tree c.clock).card)).sum_eq]
    simp only [List.map_cons,List.sum_cons,TrackedComponent.cut_tree,TrackedComponent.cut_clock,
      Bool.false_eq_true,ite_false,ite_true] at ih ⊢
    have row := first_split_stock (h := c.clock) p path c.bst present positive result
    omega

theorem requests_ledger {t F m a z R L first} (run : TrackedRun t F m a z R L first) :
    m ≤ (F.map (fun c => c.tree.num_nodes)).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x c p l r F rest m a z R L first positive fresh present path result choose next ih =>
    rw [(choose.map (fun c => c.tree.num_nodes)).sum_eq]
    simp only [List.map_cons,List.sum_cons,TrackedComponent.cut_tree,
      Bool.false_eq_true,ite_false,ite_true] at ih ⊢
    have preserve : (p.finish c.tree x).num_nodes = c.tree.num_nodes := by
      rw [num_nodes_eq_length_toKeyList,p.finish_keys path,num_nodes_eq_length_toKeyList]
    have sizes := congrArg BinaryTree.num_nodes result
    rw [preserve] at sizes
    simp only [BinaryTree.num_nodes] at sizes
    omega

/-- The first global robust invoice. L counts actual visits whose last
contact was an actual same-direction double loser. No global linear
bound on L or on the fine-cell count is asserted here. -/
theorem volume (P : BinaryTree Nat) (bst : P.IsBST) {m a z R L first : Nat}
    (run : TrackedRun 1 [TrackedComponent.root P bst] m a z R L first) :
    a + m ≤ 42 * P.num_nodes + 8*L + R := by
  have native := run.erase
  have literal : Run 1 [(P,Date.initial P)] m a z R := by
    simpa only [TrackedComponent.root,TrackedComponent.erase,TrackedComponent.tree,TrackedComponent.clock,
      DatedBranch.root,List.map_cons,List.map_nil] using native
  have rotations := visits_by_records P bst literal
  have marks := run.mark_ledger
  have firsts := run.first_ledger
  have requests := run.requests_ledger
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    TrackedComponent.root,TrackedComponent.tree,TrackedComponent.clock,DatedBranch.root] at firsts requests
  have initial := unseen_size P (Date.initial P)
  omega

end TrackedRun
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.TrackedRun.erase
#print axioms SplaySplit.Perturbed.TrackedRun.mark_ledger
#print axioms SplaySplit.Perturbed.TrackedRun.first_ledger
#print axioms SplaySplit.Perturbed.TrackedRun.volume
