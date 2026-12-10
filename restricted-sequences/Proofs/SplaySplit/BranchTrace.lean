import SplaySplit.SubtreeBracket
import SplayTraversal.ActualComponents

/-! A literal ancestral branch of a destructive Splay split forest.
Every next tree is one genuine daughter of the just-splayed root.
Earlier split keys are therefore strict separators of the entire later
component, and every current frame lies in its true unsplit interval. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
noncomputable section

abbrev Tree := BinaryTree Nat

/-- The key `cut` lies strictly on one side of the whole active tree. -/
def SeparatedFrom (T : Tree) (cut : Nat) : Prop :=
  (∀ y ∈ T, y < cut) ∨ (∀ y ∈ T, cut < y)

structure BranchTrace (n : Nat) where
  tree : Fin (n + 1) → Tree
  query : Fin n → Nat
  initial_bst : (tree 0).IsBST
  present : ∀ i, query i ∈ tree i.castSucc
  split : ∀ i, ∃ l r, splay (tree i.castSucc) (query i) = .node (query i) l r ∧
    (tree i.succ = l ∨ tree i.succ = r)

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem bst (s : Fin (n + 1)) : (H.tree s).IsBST := by
  induction s using Fin.induction with
  | zero => exact H.initial_bst
  | succ i ih =>
    obtain ⟨l, r, result, next⟩ := H.split i
    have ordered := IsBST_splay (H.tree i.castSucc) (H.query i) ih
    rw [result] at ordered
    rcases next with left | right
    · rw [left]
      exact IsBST_left_of_IsBST ordered
    · rw [right]
      exact IsBST_right_of_IsBST ordered

theorem whole_step (i : Fin n) :
    WholeSubtree (H.tree i.succ) (splay (H.tree i.castSucc) (H.query i)) := by
  obtain ⟨l, r, result, next⟩ := H.split i
  rw [result]
  rcases next with left | right
  · rw [left]
    exact .left .root
  · rw [right]
    exact .right .root

theorem keys_antitone (y : Nat) : Antitone (fun s => y ∈ H.tree s) := by
  apply Fin.antitone_iff_succ_le.2
  intro i later
  exact Date.next_member.1 ((H.whole_step i).key_mem later)

theorem old_cut (u : Fin n) (s : Fin (n + 1)) (old : u.val < s.val) :
    SeparatedFrom (H.tree s) (H.query u) := by
  obtain ⟨l, r, result, next⟩ := H.split u
  have ordered := IsBST_splay (H.tree u.castSucc) (H.query u) (H.bst u.castSucc)
  rw [result] at ordered
  have retained (y : Nat) (m : y ∈ H.tree s) : y ∈ H.tree u.succ :=
    H.keys_antitone y (show u.succ ≤ s from old) m
  rcases next with left | right
  · left
    intro y ym
    exact lt_of_IsBST_left _ _ _ ordered (left ▸ retained y ym)
  · right
    intro y ym
    exact gt_of_IsBST_right _ _ _ ordered (right ▸ retained y ym)

/-- Every current component key, including every native mate on its
search path, is between the nearest earlier split pivots. -/
theorem in_component (i : Fin n) {y : Nat} (m : y ∈ H.tree i.castSucc) :
    InComponent H.query i y := by
  constructor
  · intro u ui lower
    rcases H.old_cut u i.castSucc ui with below | above
    · have opposite := below _ (H.present i)
      omega
    · exact above _ m
  · intro u ui upper
    rcases H.old_cut u i.castSucc ui with below | above
    · exact below _ m
    · have opposite := above _ (H.present i)
      omega

theorem injective : Function.Injective H.query := by
  intro i j same
  by_contra different
  rcases lt_or_gt_of_ne different with ij | ji
  · rcases H.old_cut i j.castSucc ij with below | above
    · have bad := below _ (H.present j)
      omega
    · have bad := above _ (H.present j)
      omega
  · rcases H.old_cut j i.castSucc ji with below | above
    · have bad := below _ (H.present i)
      omega
    · have bad := above _ (H.present i)
      omega

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.BranchTrace.old_cut
#print axioms SplaySplit.BranchTrace.in_component
#print axioms SplaySplit.BranchTrace.injective
