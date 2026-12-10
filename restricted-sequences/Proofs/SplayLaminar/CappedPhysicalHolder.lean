import SplayLaminar.CappedHolder
import SplayTraversal.GapRelease

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Physical.GapHolder SplayTraversal.Fringe SplayTraversal.Physical
open BinaryTree SplayTree DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
noncomputable section

def smaller (y : Nat) (p : Option Nat) : Tree → Option Nat
  | .nil => p
  | .node x l r =>
    if y=x then p else if y<x then smaller y p l else smaller y (some x) r

def keep (l h : Nat) (p : Option Nat) := p.filter (fun x=>decide (l≤x ∧ x≤h))

theorem clip_holder {T : BinaryTree Nat} (bst : T.IsBST) {y lo hi : Nat}
    (yl : lo≤y) (yh : y≤hi) (p : Option Nat)
    (eligible : ∀a,p=some a → ∀z∈T,a<z) :
    smaller y (keep lo hi p) (clip lo hi T)=keep lo hi (whereLower y p T) := by
  induction T generalizing p with
  | nil => rfl
  | node k L R il ir =>
    have left (a) (eq:p=some a) (z) (zm:z∈L) := eligible a eq z (mem_node_iff.mpr (.inr (.inl zm)))
    have right (a) (eq:p=some a) (z) (zm:z∈R) := eligible a eq z (mem_node_iff.mpr (.inr (.inr zm)))
    have kR : ∀a,some k=some a → ∀z∈R,a<z := by
      rintro a eq z zm
      obtain rfl:=Option.some.inj eq
      exact gt_of_IsBST_right _ _ _ bst zm
    by_cases kl:k<lo
    · have ky:k<y:=kl.trans_le yl
      have lost : keep lo hi p=none := by
        cases p with
        | none => rfl
        | some a =>
          have ak:=eligible a rfl k Mem.here
          simp [keep,(ak.trans kl).not_ge]
      have fresh : keep lo hi (some k)=none := by simp [keep,kl.not_ge]
      have step:=ir (IsBST_right_of_IsBST bst) (some k) kR
      simpa [clip,kl,whereLower,ky.ne',ky.not_gt,lost,fresh] using step
    by_cases hk:hi<k
    · have yk:y<k:=yh.trans_lt hk
      simpa [clip,kl,hk,whereLower,yk.ne,yk] using il (IsBST_left_of_IsBST bst) p left
    have valid: keep lo hi (some k)=some k := by simp [keep,Nat.le_of_not_gt kl,Nat.le_of_not_gt hk]
    by_cases same:y=k
    · simp [clip,kl,hk,smaller,whereLower,same]
    by_cases lt:y<k
    · simpa [clip,kl,hk,smaller,whereLower,same,lt] using il (IsBST_left_of_IsBST bst) p left
    · simpa [clip,kl,hk,smaller,whereLower,same,lt,valid] using ir (IsBST_right_of_IsBST bst) (some k) kR

theorem clip_preserves_interior {T : BinaryTree Nat} (bst : T.IsBST) {y p lo hi : Nat}
    (yl : lo≤y) (yh : y≤hi) (pl : lo≤p) (ph : p≤hi)
    (owner : whereLower y none T=some p) :
    smaller y none (clip lo hi T)=some p := by
  have eq:=clip_holder bst yl yh none (by simp)
  rw [owner] at eq
  have kept : keep lo hi (some p)=some p := by
    change (if decide (lo≤p ∧ p≤hi) then some p else none)=some p
    simp [pl,ph]
  exact eq.trans kept

theorem stored {T : Tree} (ord : T.Ordered) (p : Option Nat) {y : Nat} (ym:y∈T.inorder) :
    (y,smaller y p T)∈holders p T := by
  induction T generalizing p with
  | nil => simp [Tree.inorder] at ym
  | node k l r il ir =>
    obtain ⟨ol,orr,left,right⟩:=node_bounds ord
    rcases List.mem_append.mp ym with lm|rm
    · have lt:=left y lm
      simpa [smaller,lt,lt.ne,holders] using
        (show (y,smaller y p l)∈holders p (.node k l r) from by simp [holders,il ol p lm])
    · rcases List.mem_cons.mp rm with same|rm
      · subst k; simp [smaller,holders]
      · have gt:=right y rm
        simpa [smaller,gt.ne',gt.not_gt,holders] using
          (show (y,smaller y (some k) r)∈holders p (.node k l r) from by simp [holders,ir orr (some k) rm])

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.clip_preserves_interior
#print axioms SplayLaminar.Arm.Capped.stored
