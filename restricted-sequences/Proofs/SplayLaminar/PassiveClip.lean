import SplayLaminar.ArmCompiler
import SplayLaminar.OwnMinimum
import Mathlib.Tactic

/-! Moving a lower interval boundary across actual keys uses passive
minimum splices only. Its exact cost is the decrease in physical
dictionary cardinality, independent of numeric gaps and tree shape. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open SplayTraversal.Fringe BinaryTree SplayTree
noncomputable section

theorem passive_at {x hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (present : x∈T) (bound : x ≤ hi) :
    ∃m : NearMatch,m.before=clip x hi T ∧ m.after=clip (x+1) hi T ∧ m.pairs=0 := by
  induction T with
  | nil => exact False.elim (not_mem_nil _ present)
  | node k l r il ir =>
    rcases mem_node_iff.1 present with eq|left|right
    · subst k
      have low := clip_empty_below x hi l (fun y ym=>lt_of_IsBST_left _ _ _ bst ym)
      have skip := clip_skip (x:=x) (hi:=hi) r (fun mem=>lt_irrefl _ (gt_of_IsBST_right _ _ _ bst mem))
      refine ⟨.source x (clip x hi r),?_,?_,rfl⟩
      · simp [NearMatch.before,clip,bound.not_gt,low]
      · simpa only [NearMatch.after,clip,Nat.lt_succ_self,↓reduceIte] using skip
    · have lt := lt_of_IsBST_left _ _ _ bst left
      obtain ⟨m,pre,post,zero⟩ := il (IsBST_left_of_IsBST bst) left
      by_cases high : hi<k
      · exact ⟨m,by simpa [clip,lt.not_gt,high] using pre,
          by simpa [clip,show ¬k<x+1 by omega,high] using post,zero⟩
      have skip := clip_skip (x:=x) (hi:=hi) r (fun mem=>lt_asymm lt (gt_of_IsBST_right _ _ _ bst mem))
      refine ⟨.single k (clip x hi r) m,?_,?_,zero⟩
      · simp [clip,lt.not_gt,high,NearMatch.before,pre]
      · simp [clip,show ¬k<x+1 by omega,high,NearMatch.after,post,skip]
    · have lo := gt_of_IsBST_right _ _ _ bst right
      obtain ⟨m,pre,post,zero⟩ := ir (IsBST_right_of_IsBST bst) right
      exact ⟨m,by simpa [clip,lo] using pre,by simpa [clip,lo.trans (Nat.lt_succ_self _)] using post,zero⟩

theorem single_action (m : NearMatch) (zero : m.pairs=0) :
    History m.before m.after 1 0 := by
  have h := History.next (Action.near m) (History.nil m.after)
  simpa only [zero,↓reduceIte,Nat.add_zero] using h

theorem advance_one (T : BinaryTree Nat) (bst : T.IsBST) (lo hi : Nat) :
    ∃p,History (clip lo hi T) (clip (lo+1) hi T) p 0 ∧
      (clip (lo+1) hi T).inorder.length+p=(clip lo hi T).inorder.length := by
  by_cases high : hi<lo
  · rw [clip_void high,clip_void (high.trans (Nat.lt_succ_self _))]
    exact ⟨0,.nil _,rfl⟩
  by_cases yes : lo∈T
  · obtain ⟨m,pre,post,zero⟩ := passive_at T bst yes (Nat.le_of_not_gt high)
    refine ⟨1,pre ▸ post ▸ single_action m zero,?_⟩
    rw [←pre,←post,m.inorder,List.length_cons]
  · rw [←clip_skip T yes]
    exact ⟨0,.nil _,rfl⟩

theorem retire_batch (T : BinaryTree Nat) (bst : T.IsBST) {lo up hi : Nat} (order : lo ≤ up) :
    ∃p,History (clip lo hi T) (clip up hi T) p 0 ∧
      (clip up hi T).inorder.length+p=(clip lo hi T).inorder.length := by
  induction up,order using Nat.le_induction with
  | base => exact ⟨0,.nil _,rfl⟩
  | succ u hu ih =>
    obtain ⟨p,pre,qp⟩ := ih
    obtain ⟨q,step,qq⟩ := advance_one T bst u hi
    exact ⟨p+q,pre.append step,by omega⟩

#print axioms retire_batch
end
end SplayLaminar.ArmWord
