import SplaySplit.PerturbedCones

/-! A literal ancestral branch of a perturbed destructive split forest.
Each row consumes precisely its real search frames, then keeps one of
the two actual children of the requested root. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

structure BranchTrace (n : Nat) where
  tree : Fin (n+1) → BinaryTree Nat
  query : Fin n → Nat
  packing : Fin n → Packing Nat
  initial_bst : (tree 0).IsBST
  present : ∀ i, query i ∈ tree i.castSucc
  path : ∀ i, (packing i).frames = (descend (tree i.castSucc) (query i)).2
  split : ∀ i, ∃ l r, (packing i).finish (tree i.castSucc) (query i) = .node (query i) l r ∧
    (tree i.succ = l ∨ tree i.succ = r)

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def after (i : Fin n) := (H.packing i).finish (H.tree i.castSucc) (H.query i)

theorem bst (s : Fin (n+1)) : (H.tree s).IsBST := by
  induction s using Fin.induction with
  | zero => exact H.initial_bst
  | succ i ih =>
    obtain ⟨l,r,result,next⟩ := H.split i
    have ordered := (H.packing i).finish_bst (H.path i) ih
    rw [result] at ordered
    rcases next with left | right
    · rw [left]; exact IsBST_left_of_IsBST ordered
    · rw [right]; exact IsBST_right_of_IsBST ordered

theorem after_bst (i : Fin n) : (H.after i).IsBST :=
  (H.packing i).finish_bst (H.path i) (H.bst i.castSucc)

theorem after_member (i : Fin n) {y : Nat} : y ∈ H.after i ↔ y ∈ H.tree i.castSucc :=
  (H.packing i).finish_member (H.path i)

theorem whole_step (i : Fin n) : WholeSubtree (H.tree i.succ) (H.after i) := by
  obtain ⟨l,r,result,next⟩ := H.split i
  change WholeSubtree (H.tree i.succ) ((H.packing i).finish (H.tree i.castSucc) (H.query i))
  rw [result]
  rcases next with left | right
  · rw [left]; exact .left .root
  · rw [right]; exact .right .root

theorem keys_antitone (y : Nat) : Antitone (fun s => y ∈ H.tree s) := by
  apply Fin.antitone_iff_succ_le.2
  intro i later
  exact (H.after_member i).1 ((H.whole_step i).key_mem later)

theorem old_cut (u : Fin n) (s : Fin (n+1)) (old : u.val < s.val) :
    SplaySplit.SeparatedFrom (H.tree s) (H.query u) := by
  obtain ⟨l,r,result,next⟩ := H.split u
  have ordered := (H.packing u).finish_bst (H.path u) (H.bst u.castSucc)
  rw [result] at ordered
  have retained (y : Nat) (m : y ∈ H.tree s) : y ∈ H.tree u.succ :=
    H.keys_antitone y (show u.succ ≤ s from old) m
  rcases next with left | right
  · left; intro y ym
    exact lt_of_IsBST_left _ _ _ ordered (left ▸ retained y ym)
  · right; intro y ym
    exact gt_of_IsBST_right _ _ _ ordered (right ▸ retained y ym)

theorem in_component (i : Fin n) {y : Nat} (m : y ∈ H.tree i.castSucc) :
    InComponent H.query i y := by
  constructor
  · intro u ui lower
    rcases H.old_cut u i.castSucc ui with below | above
    · have opposite := below _ (H.present i); omega
    · exact above _ m
  · intro u ui upper
    rcases H.old_cut u i.castSucc ui with below | above
    · exact below _ m
    · have opposite := above _ (H.present i); omega

theorem injective : Function.Injective H.query := by
  intro i j same
  by_contra different
  rcases lt_or_gt_of_ne different with ij | ji
  · rcases H.old_cut i j.castSucc ij with below | above
    · have bad := below _ (H.present j); omega
    · have bad := above _ (H.present j); omega
  · rcases H.old_cut j i.castSucc ji with below | above
    · have bad := below _ (H.present i); omega
    · have bad := above _ (H.present i); omega

end BranchTrace
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.BranchTrace.old_cut
#print axioms SplaySplit.Perturbed.BranchTrace.in_component
#print axioms SplaySplit.Perturbed.BranchTrace.injective
