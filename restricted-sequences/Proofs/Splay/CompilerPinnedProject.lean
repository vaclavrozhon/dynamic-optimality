import Splay.CompilerPinnedEject
import Splay.PinnedShape

/-! An arbitrary rank map is sufficient when extracting the underlying
physical EJECT matching. Only monotonicity of the source search tree enters. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal

noncomputable def view {α : Type} [LinearOrder α] (L : α) (f : α→Nat) (C : BinaryTree Nat)
    (t : BinaryTree α) : DequeSplay.Tree := tree (rightSpineConcat ((projL L t).map f) C)

theorem view_le {α : Type} [LinearOrder α] (L : α) (f : α→Nat) (C : BinaryTree Nat)
    {k : α} {a b : BinaryTree α} (h : (BinaryTree.node k a b).IsBST) (lo : k≤L) :
    view L f C (.node k a b)=.node (f k) (tree (a.map f)) (view L f C b) := by
  unfold view
  rw [projL_node_le L k a b h lo]
  rfl

theorem view_gt {α : Type} [LinearOrder α] (L : α) (f : α→Nat) (C : BinaryTree Nat)
    {k : α} {a b : BinaryTree α} (h : (BinaryTree.node k a b).IsBST) (hi : L<k) :
    view L f C (.node k a b)=view L f C a := by
  unfold view
  rw [projL_node_gt L k a b h hi]

namespace Blocks
variable {α : Type} [LinearOrder α]

theorem project (s : Blocks α) (L : α) (f : α→Nat) (C : BinaryTree Nat)
    (input : s.before.IsBST) (output : s.after.IsBST) (high : L<s.finalKey) :
    ∃m : Matching, m.before=view L f C s.before ∧ m.after=view L f C s.after ∧
      m.volume=2*m.pairs := by
  induction s with
  | last q A =>
    change (BinaryTree.node q A .nil).IsBST at input
    refine ⟨.done (view L f C A),?_,rfl,rfl⟩
    exact (view_gt L f C input high).symm
  | pair a A b B s ih =>
    change (BinaryTree.node a A (.node b B s.before)).IsBST at input
    change (BinaryTree.node b (.node a A B) s.after).IsBST at output
    have ab : a<b := BinaryTree.gt_of_IsBST_right _ _ _ input BinaryTree.Mem.here
    have bi:=BinaryTree.IsBST_right_of_IsBST input
    have aa:=BinaryTree.IsBST_left_of_IsBST output
    by_cases lo : b≤L
    · have al:=le_trans (le_of_lt ab) lo
      obtain ⟨m,hb,ha,qty⟩:=ih (BinaryTree.IsBST_right_of_IsBST bi) (BinaryTree.IsBST_right_of_IsBST output) high
      refine ⟨.pair (f a) (tree (A.map f)) (f b) (tree (B.map f)) m,?_,?_,?_⟩
      · change _=view L f C (.node a A (.node b B s.before))
        rw [view_le L f C input al,view_le L f C bi lo,←hb];rfl
      · change _=view L f C (.node b (.node a A B) s.after)
        rw [view_le L f C output lo,←ha];rfl
      · simp [Matching.volume,Matching.pairs,qty,Nat.mul_add]
    · have bh:=lt_of_not_ge lo
      have eq : view L f C (.node a A (.node b B s.before))=view L f C (.node b (.node a A B) s.after) := by
        rw [view_gt L f C output bh]
        by_cases al : a≤L
        · rw [view_le L f C input al,view_le L f C aa al,view_gt L f C bi bh]
        · rw [view_gt L f C input (lt_of_not_ge al),view_gt L f C aa (lt_of_not_ge al)]
      exact ⟨.done (view L f C (.node a A (.node b B s.before))),rfl,eq,rfl⟩
end Blocks

theorem volume_ge (m : Matching) : 2*m.pairs ≤ m.volume := by
  induction m <;> simp_all [Matching.pairs,Matching.volume] <;> omega

private theorem even_row (m : Matching) (h : m.volume=2*m.pairs) :
    ∃k,Row m.before m.after 0 0 k 0 := by
  cases m with
  | done t => exact ⟨0,.quiet t⟩
  | single v a m => have := volume_ge m;simp [Matching.volume,Matching.pairs] at h;omega
  | pair a A b B m =>
    have short : m.volume≤3*(m.pairs+1) := by simp [Matching.volume,Matching.pairs] at h;omega
    exact ⟨_,.matchRoot _ _ _ _ m short⟩

theorem eject_row {α : Type} [LinearOrder α] (L : α) (f : α→Nat) (C : BinaryTree Nat)
    (t : BinaryTree α) (h : t.IsBST) (h' : (ejectCascade t).IsBST)
    (q : α) (max : t.maxKey?=some q) (high : L<q) :
    ∃k,Row (view L f C t) (view L f C (ejectCascade t)) 0 0 k 0 := by
  have non : t≠.nil := by rintro rfl;simp [BinaryTree.maxKey?] at max
  rcases Blocks.cover t non with ⟨s,rfl⟩|⟨a,A,s,rfl⟩
  · rw [s.eject h] at h' ⊢
    have last : s.finalKey=q:=Option.some.inj (s.max_before.symm.trans max)
    obtain ⟨m,b,d,len⟩:=s.project L f C h h' (last ▸ high)
    rw [←b,←d]
    exact even_row m len
  · rw [s.eject_one a A h] at h' ⊢
    have last : s.finalKey=q := by
      simpa [BinaryTree.maxKey?,s.max_before] using max
    by_cases al : a≤L
    · obtain ⟨m,b,d,len⟩:=s.project L f C (BinaryTree.IsBST_right_of_IsBST h)
        (BinaryTree.IsBST_right_of_IsBST h') (last ▸ high)
      rw [view_le L f C h al,view_le L f C h' al,←b,←d]
      exact ⟨_,.matchTail _ _ m (by omega)⟩
    · rw [view_gt L f C h (lt_of_not_ge al),view_gt L f C h' (lt_of_not_ge al)]
      exact ⟨0,.quiet _⟩
end DequeSplay.RightCompiler.Pinned
