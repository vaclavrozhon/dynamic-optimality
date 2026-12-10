import Splay.PinnedShape

namespace DequeSplay.RightCompiler.Pinned
open SplayTree

def frames : BinaryTree Nat→List (Nat×DequeSplay.Tree)
  | .nil => []
  | .node x A B => (x,tree A)::frames B

theorem concat_frames (u v : BinaryTree Nat) :
    tree (rightSpineConcat u v)=Sheltered.chain (frames u) (tree v) := by
  induction u with
  | nil => rfl
  | node x A B _ ih => simp only [rightSpineConcat,tree,Sheltered.chain,frames,ih]

theorem sheltered_row (u : BinaryTree Nat) (z : Nat) (C : BinaryTree Nat) :
    ∃k,Row (tree (rightSpineConcat u (.node z .nil C))) (tree (.node z u C)) 0 0 k 0 := by
  cases u with
  | nil => exact ⟨0,.quiet _⟩
  | node a A B =>
    have old := concat_frames B (.node z .nil C)
    have empty := concat_frames B .nil
    have con_nil (u : BinaryTree Nat) : rightSpineConcat u .nil=u := by
      induction u <;> simp_all [rightSpineConcat]
    rw [con_nil] at empty
    change ∃k,Row (.node a (tree A) (tree (rightSpineConcat B (.node z .nil C))))
      (.node z (.node a (tree A) (tree B)) (tree C)) 0 0 k 0
    rw [old,empty]
    exact ⟨_,.sheltered a z (tree A) .nil (tree C) (frames B)⟩
end DequeSplay.RightCompiler.Pinned
