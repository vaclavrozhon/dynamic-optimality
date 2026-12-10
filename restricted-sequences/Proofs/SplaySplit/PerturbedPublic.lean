import TraversalPublic.PerturbedSplitSpecification
import SplaySplit.PerturbedLinear

/-! Adapter from a separately defined primitive-rotation process. No clocks,
loss labels or abstract rearrangements occur in the public specification.
Every row becomes the identical packing with the same physical output and
exact extra-single count. Actual chronological prefixes are completed only
by zero-rotation root deletions. -/
namespace TraversalReview
open BinaryTree SplayTree
open _root_.SplaySplit.Perturbed

private theorem zig_extra {α : Type} (f : Frame α) (p : Packing α) :
    (Packing.zig f p).extra = (if p.frames.isEmpty then 0 else 1) + p.extra := by
  cases p <;> simp [Packing.extra,Packing.extraKeys,Packing.frames,Nat.add_comm]

theorem BudgetedUp.packing {α : Type} {fs : List (Frame α)}
    {c result : BinaryTree α} {R : Nat} (row : BudgetedUp fs c result R) :
    ∃ p : Packing α, p.frames = fs ∧ p.run c = result ∧ p.extra = R := by
  induction row with
  | done c => exact ⟨.done,rfl,rfl,rfl⟩
  | @single f fs c result R next ih =>
    obtain ⟨p,frames,finish,extra⟩ := ih
    refine ⟨.zig f p,by simp [Packing.frames,frames],?_,?_⟩
    · simpa only [Packing.run,splayUp,singleUp] using finish
    · simp only [zig_extra,frames,extra]
  | @double f g fs c result R next ih =>
    obtain ⟨p,frames,finish,extra⟩ := ih
    refine ⟨.double f g p,by simp [Packing.frames,frames],?_,?_⟩
    · simpa only [Packing.run,splayUp,doubleUp] using finish
    · simpa only [Packing.extra,Packing.extraKeys] using extra

namespace PerturbedSplitRun
noncomputable section

private inductive Pending : List (BinaryTree Nat) → Nat → Nat → Prop where
  | nil : Pending [] 0 0
  | cons {T : BinaryTree Nat} {rest : List (BinaryTree Nat)} {a R : Nat}
      (head : CompletePlan T) (tail : Pending rest a R) :
      Pending (T :: rest) (head.rotations+a) (head.extra+R)

private theorem Pending.reorder {F G : List (BinaryTree Nat)} (perm : F.Perm G) :
    ∀ {a R}, Pending F a R → Pending G a R := by
  induction perm with
  | nil => exact fun p => p
  | cons T _ ih =>
    intro a R p
    cases p with
    | cons head tail => exact .cons head (ih tail)
  | swap T U F =>
    intro a R p
    cases p with
    | cons first tail =>
      cases tail with
      | cons second rest =>
        simpa [Nat.add_left_comm,Nat.add_assoc] using
          (Pending.cons second (Pending.cons first rest))
  | trans _ _ first second => exact fun p => second (first p)

private theorem stopped (F : List (BinaryTree Nat)) : Pending F 0 0 := by
  induction F with
  | nil => exact .nil
  | cons T rest ih =>
    simpa only [CompletePlan.roots_rotations,CompletePlan.roots_extra,Nat.zero_add] using
      Pending.cons (CompletePlan.roots T) ih

private theorem pending {F : List (BinaryTree Nat)} {m a R : Nat}
    (run : PerturbedSplitRun F m a R) : Pending F a R := by
  induction run with
  | stop F => exact stopped F
  | @split F rest T l r x m a rowExtra remainingExtra choose present row next ih =>
    obtain ⟨p,path,after,extra⟩ := row.packing
    apply Pending.reorder choose.symm
    cases ih with
    | cons left remaining =>
      cases remaining with
      | cons right unchanged =>
        simpa [CompletePlan.rotations,CompletePlan.extra,path,extra,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          (Pending.cons (.cut x l r present ⟨p,path,after⟩ left right) unchanged)

theorem complete_actual {T : BinaryTree Nat} {m a R : Nat}
    (run : PerturbedSplitRun [T] m a R) :
    ∃ plan : CompletePlan T, plan.rotations = a ∧ plan.extra = R := by
  cases pending run with
  | cons head tail =>
    cases tail
    simp only [Nat.add_zero]
    exact ⟨head,rfl,rfl⟩

theorem requests_le {F : List (BinaryTree Nat)} {m a R : Nat}
    (run : PerturbedSplitRun F m a R) : m ≤ (F.map BinaryTree.num_nodes).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | @split F rest T l r x m a rowExtra remainingExtra choose present row next ih =>
    rw [(choose.map BinaryTree.num_nodes).sum_eq]
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    obtain ⟨p,path,after,extra⟩ := row.packing
    have size := congrArg List.length (p.finish_keys path)
    rw [Packing.finish,after] at size
    simp only [toKeyList,List.length_cons,List.length_append,List.length_nil,
      ←num_nodes_eq_length_toKeyList] at size
    omega

end
end PerturbedSplitRun

theorem perturbed_splay_split : PerturbedSplitBound := by
  obtain ⟨C,positive,full⟩ := CompletePlan.visits_linear
  refine ⟨C,positive,?_⟩
  intro T bst m a R run
  obtain ⟨plan,rotations,extra⟩ := run.complete_actual
  have count := run.requests_le
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at count
  have volume := plan.visits bst
  have bound := full plan bst
  rw [extra] at bound
  have smaller : a+m ≤ plan.visitVolume := by
    change a+m ≤ (plan.rows.map (fun row => row.hits.card)).sum
    rw [volume,rotations]
    omega
  exact smaller.trans bound

end TraversalReview
#print axioms TraversalReview.BudgetedUp.packing
#print axioms TraversalReview.PerturbedSplitRun.complete_actual
#print axioms TraversalReview.PerturbedSplitRun.requests_le
#print axioms TraversalReview.perturbed_splay_split
